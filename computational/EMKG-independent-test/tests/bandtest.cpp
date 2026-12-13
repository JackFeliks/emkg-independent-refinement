// From the package root on macOS:
// clang++ -std=c++17 -O3 tests/bandtest.cpp -framework Accelerate -o /tmp/bandtest
#include "../bandsolve.hpp"
#include <chrono>
#include <cstdio>
#include <random>
#include <stdexcept>

namespace {
constexpr int w = 22;
using Vec = std::vector<double>;
using Clock = std::chrono::steady_clock;
double milliseconds(Clock::time_point start) {
    return std::chrono::duration<double, std::milli>(Clock::now()-start).count();
}
void check(bool ok) {
    if (!ok) throw std::runtime_error("periodic Jacobian test failed");
}

// Evaluate the stencil directly in spatial order, independently of band packing.
Vec apply_stencil(const Vec& A, const Vec& x) {
    const int L = int(x.size())/w;
    Vec b(x.size());
    for (int i = 0; i < L; ++i)
        for (int k = 0; k < 5; ++k)
            for (int r = 0; r < w; ++r)
                for (int c = 0; c < w; ++c)
                    b[i*w+r] += A[((5*i+k)*w+r)*w+c]*x[((i+k+L-2)%L)*w+c];
    return b;
}

double distance(const Vec& x, const Vec& y) {
    double m = 0;
    for (std::size_t i = 0; i < x.size(); ++i) {
        double d = std::abs(x[i]-y[i]);
        check(std::isfinite(d));
        m = std::max(m,d);
    }
    return m;
}

void random_case(int L) {
    std::mt19937_64 rng(20261213+L);
    std::uniform_real_distribution<double> sample(-1,1);
    Vec x(w*L), A(5*w*w*L);
    for (double& v : A) v = sample(rng)/(5*w);
    for (int i = 0; i < L; ++i)
        for (int r = 0; r < w; ++r)
            A[((5*i+2)*w+r)*w+r] += 1.1;
    EMKGBandLU lu;
    auto start = Clock::now();
    check(lu.factor(L,A.data()) == 0);
    const double factor_ms = milliseconds(start);
    double total = 0, e = 0, residual = 0;
    constexpr int repetitions = 4;
    for (int k = 0; k < repetitions; ++k) {
        for (double& v : x) v = sample(rng);
        const Vec b = apply_stencil(A,x);
        Vec z = b;
        start = Clock::now();
        check(lu.solve(z.data()) == 0);
        total += milliseconds(start);
        e = std::max(e,distance(z,x));
        residual = std::max(residual,distance(apply_stencil(A,z),b));
    }
    check(e < 1e-12 && residual < 1e-12);
    std::printf("L=%4d norm_inf_error=%.3g norm_inf_residual=%.3g factor_ms=%.2f solve_ms=%.2f\n",
                L,e,residual,factor_ms,total/repetitions);
}
void edges() {
    // Both signs of the outer diagonal, no diagonal block, mandatory pivoting,
    // first/last component transposition, and both even and odd periods.
    for (int L : {8,9,13,16}) {
        Vec A(5*L*w*w), x(L*w);
        for (int i = 0; i < L*w; ++i) x[i] = i+1;
        for (int d : {-2,-1,0,1,2}) {
            std::fill(A.begin(),A.end(),0.0);
            for (int i = 0; i < L; ++i)
                for (int r = 0; r < w; ++r)
                    A[((5*i+2+d)*w+r)*w+(w-1-r)] = 1;
            Vec b = apply_stencil(A,x);
            check(band_solve(L,A.data(),b.data()) == 0 && b == x);
        }
        std::fill(A.begin(),A.end(),0.0);
        Vec b = x;
        check(band_solve(L,A.data(),b.data()) > 0 && b == x);
        check(band_solve(7,A.data(),b.data()) < 0 && b == x);
    }
}
}

int main() {
    edges();
    for (int L : {8,9,17,64,127,512,2048}) random_case(L);
    std::puts("PASS periodic band solve, cyclic pivots, singular rejection and factor reuse");
}
