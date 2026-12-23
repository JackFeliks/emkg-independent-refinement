#pragma once
#include <bit>
#include <cstdint>
#include <limits>
#include <cmath>
#include <algorithm>
#include <stdexcept>
#include <cfenv>
// Elementary binary64 intervals. Requires strict IEEE operations with gradual
// underflow. One outward step encloses each rounded primitive including zero.
static_assert(std::numeric_limits<double>::is_iec559 && sizeof(double)==8);
inline double up(double);
inline double down(double x){return -up(-x);}
inline double up(double x){if(!std::isfinite(x))throw std::domain_error("nonfinite step");
if(x==0.)return std::numeric_limits<double>::denorm_min();
auto v=std::bit_cast<uint64_t>(x); return std::bit_cast<double>(v+(x<0.?-1:1));}
struct I {
    double l,u;
    I():l(0),u(0){}
    I(double a):I(a,a){}
    I(double a,double b):l(a),u(b){
        if(!(a<=b && std::isfinite(a) && std::isfinite(b)))
            throw std::domain_error("interval overflow");
    }
    bool zero() const{return l==0 && u==0;}
    double mag() const{return std::max(-l,u);}
};
inline I operator-(I a){return {-a.u,-a.l};}
inline I operator+(I a,I b){
    if(a.zero())return b;
    if(b.zero())return a;
    return {down(a.l+b.l),up(a.u+b.u)};
}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
    if(a.zero()||b.zero())return {};
    double p=a.l*b.l,q=a.l*b.u,r=a.u*b.l,s=a.u*b.u;
    return {down(std::min({p,q,r,s})),up(std::max({p,q,r,s}))};
}
inline I operator/(I a,I b){
    if(b.l<=0 && b.u>=0)throw std::domain_error("zero in denominator");
    return a*I(down(1./b.u),up(1./b.l));
}
inline I& operator+=(I &a,I b){return a=a+b;}
inline I isqrt(I a){
    if(a.l<=0)throw std::domain_error("nonpositive sqrt");
    double l=down(down(std::sqrt(a.l))),u=up(up(std::sqrt(a.u)));
    if(l<0 || (I(l)*l).u>a.l || (I(u)*u).l<a.u)
        throw std::domain_error("sqrt check");
    return {l,u};
}
// Taylor through degree 32 (sin through 31), with uniform 4^33 / 33! < 1e-17.
inline I trig(I a,int odd){
    if(a.mag()>4)throw std::domain_error("angle");
    I t=a*a,v(1.);
    for(int j=32-odd;j>=2;j-=2)v=1.-t*v/(j*(j-1));
    return (odd?a*v:v)+I(-1.e-17,1.e-17);
}
inline I isin(I a){return trig(a,1);}
inline I icos(I a){return trig(a,0);}
// 2*pi in hex; checked independently against rational Machin enclosures.
inline const I tauInterval{0x1.921fb54442d18p+2,0x1.921fb54442d19p+2};
