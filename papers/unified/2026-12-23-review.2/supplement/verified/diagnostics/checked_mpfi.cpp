// EXP-EMKG-D2-001 Stage 6: 256-bit MPFI rigorous interval enclosure across ALL 8192 sites
// of c_0, Lam_max, C_coeff, and exact canonical chord Q_quad = |grad_{q,N}(c^2) . f_{q,N}(u)|
// (including Lie + driver spatial derivatives D_1 q, D_1 N, D_1 b on the certified box B_i).
#include <mpfi.h>
#include <mpfr.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>

struct Iv {
    mpfi_t v;
    Iv() { mpfi_init2(v, 256); mpfi_set_d(v, 0.0); }
    Iv(double d) { mpfi_init2(v, 256); mpfi_set_d(v, d); }
    Iv(double lo, double hi) { mpfi_init2(v, 256); mpfi_interv_d(v, lo, hi); }
    Iv(const Iv& o) { mpfi_init2(v, 256); mpfi_set(v, o.v); }
    Iv& operator=(const Iv& o) { if (this != &o) mpfi_set(v, o.v); return *this; }
    ~Iv() { mpfi_clear(v); }
    double lo() const { mpfr_t t; mpfr_init2(t, 256); mpfi_get_left(t, v); double r = mpfr_get_d(t, MPFR_RNDD); mpfr_clear(t); return r; }
    double hi() const { mpfr_t t; mpfr_init2(t, 256); mpfi_get_right(t, v); double r = mpfr_get_d(t, MPFR_RNDU); mpfr_clear(t); return r; }
};
static inline Iv operator+(const Iv& a, const Iv& b) { Iv r; mpfi_add(r.v, a.v, b.v); return r; }
static inline Iv operator-(const Iv& a, const Iv& b) { Iv r; mpfi_sub(r.v, a.v, b.v); return r; }
static inline Iv operator-(const Iv& a) { Iv r; mpfi_neg(r.v, a.v); return r; }
static inline Iv operator*(const Iv& a, const Iv& b) { Iv r; mpfi_mul(r.v, a.v, b.v); return r; }
static inline Iv operator/(const Iv& a, const Iv& b) { Iv r; mpfi_div(r.v, a.v, b.v); return r; }
static inline Iv isqrt(const Iv& a) { Iv r; mpfi_sqrt(r.v, a.v); return r; }
static inline Iv iabs(const Iv& a) { Iv r; mpfi_abs(r.v, a.v); return r; }
static inline Iv sq(const Iv& a) { Iv r; mpfi_sqr(r.v, a.v); return r; }

int main(int argc, char** argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <binary_state_f64_2xLx22> <pad_override_or_neg1> [L=8192]\n", argv[0]);
        return 1;
    }
    const int L = (argc >= 4) ? std::atoi(argv[3]) : 8192;
    const int D = 22;
    const double h = 2.0 * std::acos(-1.0) / L;
    const Iv d_inv = Iv(0.5) / (Iv(0x1.921fb54442d18p+2,0x1.921fb54442d19p+2)/Iv(double(L)));
    double pad_override = std::atof(argv[2]);

    FILE* fp = std::fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 1; }
    std::vector<double> center(L * D), radius(L * D);
    if (std::fread(center.data(), sizeof(double), L * D, fp) != (size_t)(L * D) ||
        std::fread(radius.data(), sizeof(double), L * D, fp) != (size_t)(L * D)) {
        fprintf(stderr, "short read\n"); return 1;
    }
    std::fclose(fp);

    auto get_iv = [&](int i, int j) -> Iv {
        double c = center[i * D + j];
        double r = (pad_override >= 0.0) ? pad_override : radius[i * D + j];
        return Iv(c) + Iv(-r, r);
    };

    double min_c0 = 1e300, max_Lam = 0.0, max_Ccoeff = 0.0, max_Qquad = 0.0, max_Qquad_alg = 0.0;
    int i_min_c0 = -1, i_max_C = -1, i_max_Q = -1;
    double max_vel_qN = 0.0;

    for (int i = 0; i < L; ++i) {
        int il = (i + L - 1) % L, ir = (i + 1) % L;
        Iv q0 = get_iv(i, 0), q1 = get_iv(i, 1), q2 = get_iv(i, 2), q3 = get_iv(i, 3);
        Iv N  = get_iv(i, 4), bx = get_iv(i, 5), by = get_iv(i, 6);
        Iv P0 = get_iv(i, 11), P1 = get_iv(i, 12), P2 = get_iv(i, 13), P3 = get_iv(i, 14);
        Iv s  = get_iv(i, 15);

        // Central spatial derivatives y[a] = (r[a] - l[a]) / (2h) for a=0..6
        Iv y0 = Iv(d_inv) * (get_iv(ir, 0) - get_iv(il, 0));
        Iv y1 = Iv(d_inv) * (get_iv(ir, 1) - get_iv(il, 1));
        Iv y3 = Iv(d_inv) * (get_iv(ir, 3) - get_iv(il, 3));
        Iv y4 = Iv(d_inv) * (get_iv(ir, 4) - get_iv(il, 4));
        Iv y5 = Iv(d_inv) * (get_iv(ir, 5) - get_iv(il, 5));
        Iv y6 = Iv(d_inv) * (get_iv(ir, 6) - get_iv(il, 6));

        Iv det2 = q0 * q1 - sq(q3);
        if (!(det2.lo()>0 && q0.lo()>0 && q2.lo()>0 && N.lo()>0)) {
            printf("{\"error\":\"det2_nonpositive\",\"site\":%d,\"det2_lo\":%.17g}\n", i, det2.lo());
            return 0;
        }
        Iv inv2 = Iv(1.0) / det2;
        Iv vol = isqrt(det2 * q2);
        Iv ivol = Iv(1.0) / vol;

        Iv c2 = sq(N) * q1 * inv2;
        // Exact partial derivatives of c^2 = N^2 * q1 / (q0*q1 - q3^2)
        Iv dc2_dq0 = -sq(N) * sq(q1) * sq(inv2);
        Iv dc2_dq1 = -sq(N) * sq(q3) * sq(inv2);
        Iv dc2_dq3 = Iv(2.0) * sq(N) * q1 * q3 * sq(inv2);
        Iv dc2_dN  = Iv(2.0) * N * q1 * inv2;
        Iv Ccoeff = isqrt(sq(dc2_dq0) + sq(dc2_dq1) + sq(dc2_dq3) + sq(dc2_dN));

        // Exact canonical velocities f_{q0}, f_{q1}, f_{q3}, f_N = dH/dP from lattice.hpp:55,80-86
        // qp = q * P (symmetric 2x2 + z):
        Iv qp00 = q0 * P0 + q3 * P3;
        Iv qp01 = q0 * P3 + q3 * P1;
        Iv qp10 = q3 * P0 + q1 * P3;
        Iv qp11 = q3 * P3 + q1 * P1;
        Iv qp22 = q2 * P2;
        Iv tau = qp00 + qp11 + qp22;

        // d(kin)/dP: kin = N*ivol*(tr((qP)^2) - 0.5*tau^2)
        // d(tr((qP)^2))/dP_{ab} = 2*(q*P*q)_{ab}; d(0.5*tau^2)/dP_{ab} = tau * q_{ab}
        // Remember col=14 (P3) appears TWICE in symmetric matrix P, and lattice.hpp:141 multiplies row 3 by 0.5!
        // So dq_0/dt = dH/dP_0 = N*ivol*(2*(qPq)_00 - tau*q0) - 0.5*N^2*ivol*s*q0 + bx*y0 + 2*(q0*y5 + q3*y6)
        //    dq_1/dt = dH/dP_1 = N*ivol*(2*(qPq)_11 - tau*q1) - 0.5*N^2*ivol*s*q1 + bx*y1
        //    dq_3/dt = 0.5*dH/dP_3 = N*ivol*(2*(qPq)_01 - tau*q3) - 0.5*N^2*ivol*s*q3 + bx*y3 + (q3*y5 + q1*y6)
        //    dN/dt   = dH/ds   = bx*y4 - 0.5*N^2*ivol*tau + 0.25*N^3*ivol*s
        Iv qPq00 = qp00 * q0 + qp01 * q3;
        Iv qPq11 = qp10 * q3 + qp11 * q1;
        Iv qPq01 = qp00 * q3 + qp01 * q1;

        Iv fq0_alg = N * ivol * (Iv(2.0) * qPq00 - tau * q0) - Iv(0.5) * sq(N) * ivol * s * q0;
        Iv fq1_alg = N * ivol * (Iv(2.0) * qPq11 - tau * q1) - Iv(0.5) * sq(N) * ivol * s * q1;
        Iv fq3_alg = N * ivol * (Iv(2.0) * qPq01 - tau * q3) - Iv(0.5) * sq(N) * ivol * s * q3;
        Iv fN_alg  = -Iv(0.5) * sq(N) * ivol * tau + Iv(0.25) * sq(N) * N * ivol * s;

        Iv fq0 = fq0_alg + bx * y0 + Iv(2.0) * (q0 * y5 + q3 * y6);
        Iv fq1 = fq1_alg + bx * y1;
        Iv fq3 = fq3_alg + bx * y3 + (q3 * y5 + q1 * y6);
        Iv fN  = fN_alg  + bx * y4;

        Iv dc2_dt_alg = dc2_dq0 * fq0_alg + dc2_dq1 * fq1_alg + dc2_dq3 * fq3_alg + dc2_dN * fN_alg;
        Iv dc2_dt     = dc2_dq0 * fq0     + dc2_dq1 * fq1     + dc2_dq3 * fq3     + dc2_dN * fN;

        Iv vel_norm = isqrt(sq(fq0) + sq(fq1) + sq(fq3) + sq(fN));

        double c0_i = std::min(1.0, c2.lo());
        double Lam_i = std::max(1.0, c2.hi());
        double Cc_i = Ccoeff.hi();
        double Q_i = iabs(dc2_dt).hi();
        double Qa_i = iabs(dc2_dt_alg).hi();

        if (!(std::isfinite(c0_i) && std::isfinite(Lam_i) && std::isfinite(Cc_i) && std::isfinite(Q_i))) std::abort(); if (c0_i < min_c0) { min_c0 = c0_i; i_min_c0 = i; }
        if (Lam_i > max_Lam) max_Lam = Lam_i;
        if (Cc_i > max_Ccoeff) { max_Ccoeff = Cc_i; i_max_C = i; }
        if (Q_i > max_Qquad) { max_Qquad = Q_i; i_max_Q = i; }
        if (Qa_i > max_Qquad_alg) max_Qquad_alg = Qa_i;
        if (vel_norm.hi() > max_vel_qN) max_vel_qN = vel_norm.hi();
    }

    printf("{\"sites\":%d,\"pad_override\":%.17g,\"c0_lo\":%.17g,\"i_min_c0\":%d,"
           "\"Lam_max_hi\":%.17g,\"C_coeff_hi\":%.17g,\"i_max_C\":%d,"
           "\"Q_quad_full_hi\":%.17g,\"i_max_Q\":%d,\"Q_quad_alg_hi\":%.17g,"
           "\"max_vel_qN_hi\":%.17g}\n",
           L, pad_override, min_c0, i_min_c0, max_Lam, max_Ccoeff, i_max_C,
           max_Qquad, i_max_Q, max_Qquad_alg, max_vel_qN);
    return 0;
}
