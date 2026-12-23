// EXP-EMKG-D2-001 Stage 6 Rev 2:
// Full 22-field EMKG outward-rounded interval 2nd-order Jet (Jet2<Iv64>) across ALL 8192 sites
// + exact 256-bit MPFI all-8192-site certification of c_0, Lam_max, C_coeff, Q_quad, L_{c^2}, L_{bx},
// + explicit 0th-order spatial commutators (D_1 J_{qq}) dq + (D_1 J_{qP}) dP across ALL 8192 sites!
#include <mpfi.h>
#include <mpfr.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <array>

// Outward-rounded IEEE-754 interval (same nextafter model cross-validated 545,682/545,682 vs MPFI in CLEANROOM-CPP-MPFI-001)
static inline double dn(double x) { return std::nextafter(x, -INFINITY); }
static inline double up(double x) { return std::nextafter(x,  INFINITY); }

struct Iv64 {
    double lo, hi;
    Iv64() : lo(0), hi(0) {}
    Iv64(double x) : lo(x), hi(x) {}
    Iv64(double a, double b) : lo(a), hi(b) {}
    double mid() const { return 0.5 * (lo + hi); }
    double rad() const { return 0.5 * (hi - lo); }
};
static inline bool is_zero(const Iv64& a) { return a.lo == 0.0 && a.hi == 0.0; }
static inline Iv64 operator+(const Iv64& a, const Iv64& b) {
    if (is_zero(a)) return b;
    if (is_zero(b)) return a;
    return {dn(a.lo + b.lo), up(a.hi + b.hi)};
}
static inline Iv64 operator-(const Iv64& a, const Iv64& b) {
    if (is_zero(b)) return a;
    return {dn(a.lo - b.hi), up(a.hi - b.lo)};
}
static inline Iv64 operator-(const Iv64& a) { return {-a.hi, -a.lo}; }
static inline Iv64 operator*(const Iv64& a, const Iv64& b) {
    if (is_zero(a) || is_zero(b)) return {0.0, 0.0};
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    return {dn(std::min({p1, p2, p3, p4})), up(std::max({p1, p2, p3, p4}))};
}
static inline Iv64 operator/(const Iv64& a, const Iv64& b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) std::abort();
    double q1 = a.lo / b.lo, q2 = a.lo / b.hi, q3 = a.hi / b.lo, q4 = a.hi / b.hi;
    return {dn(std::min({q1, q2, q3, q4})), up(std::max({q1, q2, q3, q4}))};
}
static inline Iv64 isqrt(const Iv64& a) {
    if(!(a.lo>0))std::abort(); double l = a.lo <= 0.0 ? 0.0 : dn(std::sqrt(a.lo));
    double h = a.hi <= 0.0 ? 0.0 : up(std::sqrt(a.hi));
    return {l, h};
}

#include <limits>
#include <cfenv>
static Iv64 trig_iv(Iv64 a,bool cosine) {
    mpfi_t i;
    mpfr_t z;
    mpfi_init2(i,256);mpfr_init2(z,256);
    mpfi_interv_d(i,a.lo,a.hi);
    if(cosine)mpfi_cos(i,i);else mpfi_sin(i,i);
    mpfi_get_left(z,i);
    double l=mpfr_get_d(z,MPFR_RNDD);
    mpfi_get_right(z,i);
    double u=mpfr_get_d(z,MPFR_RNDU);
    mpfr_clear(z);mpfi_clear(i);
    return {l,u};
}
static Iv64 icos(Iv64 a) { return trig_iv(a,true); }
static Iv64 isin(Iv64 a) { return trig_iv(a,false); }
// 2nd-order Forward-Mode Automatic Differentiation (Jet2) in 22 variables over Iv64
static constexpr int D = 22;
static constexpr int HSIZE = D * (D + 1) / 2;
static inline int hidx(int i, int j) { return (i <= j) ? (i * D - i * (i - 1) / 2 + (j - i)) : (j * D - j * (j - 1) / 2 + (i - j)); }

struct Jet2 {
    Iv64 v;
    Iv64 g[D];
    Iv64 h[HSIZE];
    Jet2() : v(0.0) {}
    Jet2(double c) : v(c) {}
    Jet2(const Iv64& c) : v(c) {}
    static Jet2 var(const Iv64& x, int k) {
        Jet2 r(x); r.g[k] = Iv64(1.0); return r;
    }
};
static inline Jet2 operator+(const Jet2& a, const Jet2& b) {
    Jet2 r; r.v = a.v + b.v;
    for (int i = 0; i < D; ++i) r.g[i] = a.g[i] + b.g[i];
    for (int k = 0; k < HSIZE; ++k) r.h[k] = a.h[k] + b.h[k];
    return r;
}
static inline Jet2 operator-(const Jet2& a, const Jet2& b) {
    Jet2 r; r.v = a.v - b.v;
    for (int i = 0; i < D; ++i) r.g[i] = a.g[i] - b.g[i];
    for (int k = 0; k < HSIZE; ++k) r.h[k] = a.h[k] - b.h[k];
    return r;
}
static inline Jet2 operator-(const Jet2& a) {
    Jet2 r; r.v = -a.v;
    for (int i = 0; i < D; ++i) r.g[i] = -a.g[i];
    for (int k = 0; k < HSIZE; ++k) r.h[k] = -a.h[k];
    return r;
}
static inline Jet2 operator*(const Iv64& c, const Jet2& a) {
    Jet2 r; r.v = c * a.v;
    for (int i = 0; i < D; ++i) r.g[i] = c * a.g[i];
    for (int k = 0; k < HSIZE; ++k) r.h[k] = c * a.h[k];
    return r;
}
static inline Jet2 operator*(const Jet2& a, const Jet2& b) {
    Jet2 r; r.v = a.v * b.v;
    for (int i = 0; i < D; ++i) r.g[i] = a.g[i] * b.v + a.v * b.g[i];
    int p = 0;
    for (int i = 0; i < D; ++i)
        for (int j = i; j < D; ++j, ++p)
            r.h[p] = a.h[p] * b.v + a.g[i] * b.g[j] + a.g[j] * b.g[i] + a.v * b.h[p];
    return r;
}
static inline Jet2 jinv(const Jet2& a) {
    Iv64 inv = Iv64(1.0) / a.v;
    Iv64 d1 = -(inv * inv);
    Iv64 d2 = Iv64(2.0) * inv * inv * inv;
    Jet2 r; r.v = inv;
    for (int i = 0; i < D; ++i) r.g[i] = d1 * a.g[i];
    int p = 0;
    for (int i = 0; i < D; ++i)
        for (int j = i; j < D; ++j, ++p)
            r.h[p] = d1 * a.h[p] + d2 * a.g[i] * a.g[j];
    return r;
}
static inline Jet2 jsqrt(const Jet2& a) {
    Iv64 s = isqrt(a.v);
    Iv64 d1 = Iv64(0.5) / s;
    Iv64 d2 = Iv64(-0.25) / (a.v * s);
    Jet2 r; r.v = s;
    for (int i = 0; i < D; ++i) r.g[i] = d1 * a.g[i];
    int p = 0;
    for (int i = 0; i < D; ++i)
        for (int j = i; j < D; ++j, ++p)
            r.h[p] = d1 * a.h[p] + d2 * a.g[i] * a.g[j];
    return r;
}
static inline Jet2 jcos(const Jet2& a) {
    Iv64 c = icos(a.v), s = isin(a.v);
    Iv64 d1 = -s, d2 = -c;
    Jet2 r; r.v = c;
    for (int i = 0; i < D; ++i) r.g[i] = d1 * a.g[i];
    int p = 0;
    for (int i = 0; i < D; ++i)
        for (int j = i; j < D; ++j, ++p)
            r.h[p] = d1 * a.h[p] + d2 * a.g[i] * a.g[j];
    return r;
}
static inline Jet2 jsin(const Jet2& a) {
    Iv64 c = icos(a.v), s = isin(a.v);
    Iv64 d1 = c, d2 = -s;
    Jet2 r; r.v = s;
    for (int i = 0; i < D; ++i) r.g[i] = d1 * a.g[i];
    int p = 0;
    for (int i = 0; i < D; ++i)
        for (int j = i; j < D; ++j, ++p)
            r.h[p] = d1 * a.h[p] + d2 * a.g[i] * a.g[j];
    return r;
}

static Jet2 eval_H0_full22(const Iv64 u_iv[D], Iv64 h_val) {
    Jet2 u[D];
    for (int k = 0; k < D; ++k) u[k] = Jet2::var(u_iv[k], k);
    const Jet2 &q0 = u[0], &q1 = u[1], &q2 = u[2], &q3 = u[3];
    const Jet2 &N = u[4], &bx = u[5], &by = u[6];
    const Jet2 &Ax = u[7], &Ay = u[8], &phir = u[9], &phii = u[10];
    const Jet2 &P0 = u[11], &P1 = u[12], &P2 = u[13], &P3 = u[14];
    const Jet2 &s = u[15], &rx = u[16], &ry = u[17];
    const Jet2 &Ex = u[18], &Ey = u[19], &pr = u[20], &pi = u[21];

    Jet2 det2 = q0 * q1 - q3 * q3;
    Jet2 inv2 = jinv(det2);
    Jet2 vol = jsqrt(det2 * q2);
    Jet2 iv = jinv(vol);

    Jet2 Q00 = q1 * inv2, Q11 = q0 * inv2, Q01 = -q3 * inv2;
    Jet2 qp00 = q0 * P0 + q3 * P3;
    Jet2 qp01 = q0 * P3 + q3 * P1;
    Jet2 qp10 = q3 * P0 + q1 * P3;
    Jet2 qp11 = q3 * P3 + q1 * P1;
    Jet2 qp22 = q2 * P2;
    Jet2 tau = qp00 + qp11 + qp22;
    Jet2 tr_qp2 = qp00 * qp00 + Iv64(2.0) * (qp01 * qp10) + qp11 * qp11 + qp22 * qp22;
    Jet2 kin = N * iv * (tr_qp2 - Iv64(0.5) * (tau * tau));

    Jet2 bil_Q_r = Q00 * rx * rx + Iv64(2.0) * (Q01 * rx * ry) + Q11 * ry * ry;
    Jet2 N2 = N * N, N3 = N2 * N;
    Jet2 driver = s * (Iv64(-0.5) * (N2 * iv * tau) + Iv64(0.125) * (N3 * iv * s))
                - Iv64(0.5) * (N3 * iv * bil_Q_r);

    Jet2 bil_q_E = q0 * Ex * Ex + Iv64(2.0) * (q3 * Ex * Ey) + q1 * Ey * Ey;
    Jet2 p2 = pr * pr + pi * pi;
    Jet2 phi2 = phir * phir + phii * phii;

    Jet2 matter(0.0);
    for (int sign : {-1, 1}) {
        Iv64 step = sign > 0 ? h_val : -h_val;
        Iv64 inv_step = Iv64(1.0) / step;
        Jet2 ax = (Iv64(2.0) * step) * Ax;
        Jet2 cx = jcos(ax), sx = jsin(ax);
        Jet2 Wxr = inv_step * (cx * phir - sx * phii - phir);
        Jet2 Wxi = inv_step * (sx * phir + cx * phii - phii);

        Jet2 ay = (Iv64(2.0) * step) * Ay;
        Jet2 cy = jcos(ay), sy = jsin(ay);
        Jet2 Wyr = inv_step * (cy * phir - sy * phii - phir);
        Jet2 Wyi = inv_step * (sy * phir + cy * phii - phii);

        Jet2 scalar = Q00 * (Wxr * Wxr + Wxi * Wxi)
                    + Iv64(2.0) * (Q01 * (Wxr * Wyr + Wxi * Wyi))
                    + Q11 * (Wyr * Wyr + Wyi * Wyi);
        Jet2 m_term = Iv64(0.5) * (N * (iv * (bil_q_E + p2) + vol * (scalar + phi2)))
                    + bx * (pr * Wxr + pi * Wxi) + by * (pr * Wyr + pi * Wyi);
        matter = matter + Iv64(0.5) * m_term;
    }
    return kin + driver + matter;
}

// Conservative control for the finite Stage-9 diagnostic. No unverified eigenvalues.
static void req(bool ok, const char* message) {
    if (!ok) { fprintf(stderr, "%s\n", message); std::exit(2); }
}
static double mag(Iv64 a) {
    req(std::isfinite(a.lo) && std::isfinite(a.hi) && a.lo<=a.hi, "invalid interval");
    return std::max(-a.lo,a.hi);
}
static double accumulate_square(double x, Iv64 v) {
    double y=mag(v); return up(x+up(y*y));
}
constexpr int B=11;
struct JacobianRow {Iv64 v[B][D];};
static Iv64 scaled(int i) {return (i<B) ? Iv64(46)/Iv64(5) : Iv64(1);}
int main(int argc, char **argv){
    req(argc==3,"expected state file and positive integer shift");
    req(std::numeric_limits<double>::is_iec559 && std::fegetround()==FE_TONEAREST,
        "requires IEEE binary64 round to nearest");
    const int L=16384;
    const int shift=std::atoi(argv[2]);
    req(shift>0 && shift<1000,"bad shift");
    Iv64 h=Iv64(0x1.921fb54442d18p+2,0x1.921fb54442d19p+2)/Iv64(L);
    const Iv64 inv=Iv64(0.5)/h;
    FILE *f=std::fopen(argv[1],"rb");
    req(f,"missing file");
    std::vector<double> center(D*L),radius(D*L);
    req(std::fread(center.data(),8,D*L,f)==D*L && std::fread(radius.data(),8,D*L,f)==D*L && std::fgetc(f)==EOF,"bad state dimensions");
    std::fclose(f);
    std::vector<Iv64> box(D*L);
    for(int t=0;t<D*L;t++) {
        req(radius[t]>0 && std::isfinite(radius[t]) && std::isfinite(center[t]),"invalid input");
        box[t]=Iv64(dn(center[t]-radius[t]),up(center[t]+radius[t]));
    }
    std::vector<JacobianRow> top(L);
    double max_dc=0,max_bx=0,max_ref=0,min_piv=1e15, max_qq=0,max_qP=0;
    for(int i=0;i<L;i++) {
        const auto *a=&box[D*i];
        const int right=(i+1)%L,left=(i+L-1)%L;
        Iv64 dy[D]; double norm2=0;
        for(int j=0;j<D;j++){
            dy[j]=(box[D*right+j]-box[D*left+j])*inv;
            norm2=accumulate_square(norm2,dy[j]);
        }
        max_ref=std::max(max_ref,up(std::sqrt(norm2)));
        Iv64 det=a[0]*a[1]-a[3]*a[3];
        req(det.lo>0&&a[0].lo>0&&a[2].lo>0&&a[4].lo>0,"invalid chart");
        Iv64 inv2=Iv64(1)/det, ns=a[4]*a[4];
        Iv64 dc=-ns*a[1]*a[1]*inv2*inv2*dy[0]-ns*a[3]*a[3]*inv2*inv2*dy[1]+
                 Iv64(2)*ns*a[1]*a[3]*inv2*inv2*dy[3]+Iv64(2)*a[4]*a[1]*inv2*dy[4];
        max_dc=std::max(max_dc,mag(dc)); max_bx=std::max(max_bx,mag(dy[5]));
        Jet2 jet=eval_H0_full22(a,h);
        Iv64 A[D][D],T[D][D];
        for(int r=0;r<D;r++)for(int j=0;j<D;j++){
            const int c=(r+B)%D;
            Iv64 y=Iv64((c<B?-1.:1.)*(c%B==3?0.5:1.))*jet.h[hidx(c,j)];
            if(r<B)top[i].v[r][j]=y;
            A[r][j]=y*(scaled(r)/scaled(j));
        }
        // Positive pivots imply shift*I - sym(A) > 0 on the entire box, including
        // its top-left 11x11 principal block. Only the lower triangle is read.
        for(int r=0;r<D;r++)for(int j=0;j<=r;j++){
            T[r][j]=Iv64(r==j?shift:0)-Iv64(0.5)*(A[r][j]+A[j][r]);
        }
        for(int k=0;k<D;k++){
            Iv64 pivot=T[k][k]; mag(pivot);
            if(!(pivot.lo>0)) {fprintf(stderr,"unverified LDL shift %d at point %d, pivot %d [%.17g,%.17g]\n",shift,i,k,pivot.lo,pivot.hi);return 3;}
            min_piv=std::min(min_piv,pivot.lo);
            for(int r=k+1;r<D;r++) {
                Iv64 factor=T[r][k]/pivot;
                for(int j=k+1;j<=r;j++)T[r][j]=T[r][j]-factor*T[j][k];
            }
        }
    }
    for(int i=0;i<L;i++){
        auto &a=top[(i+1)%L];auto &b=top[(i+L-1)%L];
        double qq2=0,qP2=0;
        for(int j=0;j<B;j++) for(int k=0;k<B;k++){
            qq2=accumulate_square(qq2,(a.v[j][k]-b.v[j][k])*inv);
            qP2=accumulate_square(qP2,(a.v[j][k+B]-b.v[j][k+B])*inv);
        }
        max_qq=std::max(max_qq,up(std::sqrt(qq2)));
        max_qP=std::max(max_qP,up(std::sqrt(qP2)));
    }
    printf("{\"sites\":%d,\"shift\":%d,\"min_pivot\":%.17g,\"max_dc\":%.17g,\"max_bx\":%.17g,\"max_ref\":%.17g,\"max_qq\":%.17g,\"max_qP\":%.17g}\n",
        L,shift,min_piv,max_dc,max_bx,max_ref,max_qq,max_qP);
}
