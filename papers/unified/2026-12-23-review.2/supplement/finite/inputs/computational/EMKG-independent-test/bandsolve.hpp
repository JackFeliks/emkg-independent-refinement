#pragma once

// Periodic 5-site block Jacobian. Link with -framework Accelerate on
// macOS 13.3+ or an LP64 Fortran LAPACK (-llapack) on other platforms.
#include <algorithm>
#include <cmath>
#include <limits>
#include <vector>
#ifdef __APPLE__
#ifndef ACCELERATE_NEW_LAPACK
#define ACCELERATE_NEW_LAPACK
#endif
#include <Accelerate/Accelerate.h>
#else
extern "C" {
void dgbtrf_(const int*, const int*, const int*, const int*, double*,
             const int*, int*, int*);
void dgbtrs_(const char*, const int*, const int*, const int*, const int*,
             const double*, const int*, const int*, double*, const int*, int*);
}
#endif

class EMKGBandLU {
    // Ordering 0, L-1, 1, L-2, ... puts periodic nearest neighbors at
    // distance <= 2, hence second neighbors at distance <= 4. In scalar
    // coordinates the maximum |row - col| is 4 * width + (width - 1).
    static constexpr int width = 22;
    static constexpr int bw = 5 * width - 1;
    static constexpr int ld = 3 * bw + 1;   // includes space for pivot fill
    static int fold(int i, int L) { return std::min(2*i, 2*(L-i)-1); }
    int L_ = 0;
    std::vector<double> ab_, rhs_;
    std::vector<int> piv_;

public:
    // Input blocks[i][d+2][r][c] in row-major order couples equation r
    // at i to unknown c at (i+d) modulo L. Positive status = singular U.
    int factor(int L, const double* blocks) {
        L_ = 0;
        if (L < 8 || L > std::numeric_limits<int>::max()/width || !blocks)
            return -101;
        const int n = L * width;
        ab_.assign(std::size_t(n) * ld, 0.0);
        piv_.resize(n);
        rhs_.resize(n);
        for (int i = 0; i < L; ++i) {
            const int row = width * fold(i, L);
            for (int d = -2; d <= 2; ++d) {
                const int col = width * fold((i + d + L) % L, L);
                const auto* src = blocks + (std::size_t(i)*5 + (d+2))*width*width;
                for (int c = 0; c < width; ++c) {
                    // LAPACK column-major general band, zero-based diagonal 2*bw.
                    auto* dest = ab_.data() + std::size_t(col+c)*ld +
                                 (2*bw + (row - (col+c)));
                    for (int r = 0; r < width; ++r)
                        dest[r] = src[r*width+c];
                }
            }
        }
        int info;
        dgbtrf_(&n, &n, &bw, &bw, ab_.data(), &ld, piv_.data(), &info);
        if (info == 0) L_ = L;
        return info;
    }

    // On success replaces b[i][r] in row-major order with the solution.
    // Any failure leaves the input right-hand side intact.
    int solve(double* b) {
        if (!L_ || !b) return -102;
        const int n = L_*width, nrhs = 1;
        for (int i = 0; i < L_; ++i)
            std::copy_n(b+i*width, width, rhs_.data()+fold(i,L_)*width);
        int info;
        dgbtrs_("N", &n, &bw, &bw, &nrhs, ab_.data(), &ld, piv_.data(),
                rhs_.data(), &n, &info);
        if (info != 0) return info;
        for (double v : rhs_) if (!std::isfinite(v)) return -103;
        for (int i = 0; i < L_; ++i)
            std::copy_n(rhs_.data()+fold(i,L_)*width, width, b+i*width);
        return 0;
    }
};

inline int band_solve(int L, const double* blocks, double* b) {
    EMKGBandLU lu;
    int info = lu.factor(L, blocks);
    return info ? info : lu.solve(b);
}
