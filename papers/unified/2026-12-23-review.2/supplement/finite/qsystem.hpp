#pragma once
#include "interval.hpp"
#include <array>
namespace gr {
constexpr int N=7;
using Row=std::array<I,N>;
using Mat=std::array<Row,N>;
struct Jet {
    I v; Row d{};
    Jet() {}
    Jet(I b):v(b){}
    Jet(double b):v(b){}
};
inline Jet operator+(const Jet&a,const Jet&b){
   Jet z(a.v+b.v);for(int i=0;i<N;++i)z.d[i]=a.d[i]+b.d[i];return z;
}
inline Jet operator-(const Jet&a,const Jet&b){
   Jet z(a.v-b.v);for(int i=0;i<N;++i)z.d[i]=a.d[i]-b.d[i];return z;
}
inline Jet operator*(const Jet&a,const Jet&b){
   Jet z(a.v*b.v);for(int i=0;i<N;++i)z.d[i]=a.d[i]*b.v+a.v*b.d[i];return z;
}
inline Jet inv(const Jet&a){
   Jet z(1./a.v);for(int i=0;i<N;++i)z.d[i]=-z.v*z.v*a.d[i];return z;
}
inline Jet root(const Jet&a){
   Jet z(isqrt(a.v));for(int i=0;i<N;++i)z.d[i]=.5*a.d[i]/z.v;return z;
}
using Vec=std::array<Jet,N>;
inline Vec field(const Row& u,const Row& p,const Row& d){
    Vec m,z; for(int i=0;i<N;++i){m[i].v=u[i];m[i].d[i]=I(1.);}
    Jet a=m[0], b=m[1], c=m[2], g=m[3], n=m[4], bx=m[5];
    Jet A=p[0],B=p[1],C=p[2],G=p[3],s=p[4],r=p[5],t=p[6];
    Jet da=d[0],db=d[1],dc=d[2],dg=d[3],dn=d[4],dx=d[5],dy=d[6];
    Jet det=a*b-g*g, iv=inv(root(det*c)),K=n*iv, half=n*.5*s;
    Jet tau=a*A+b*B+c*C+2.*g*G;
    z[0]=K*(a*(a*A+2.*g*G-b*B-c*C-half)+2.*g*g*B)+bx*da+2.*(a*dx+g*dy);
    z[1]=K*(b*(b*B+2.*g*G-a*A-c*C-half)+2.*g*g*A)+bx*db;
    z[2]=K*c*(c*C-a*A-2.*g*G-b*B-half)+bx*dc;
    z[3]=K*(g*(a*A+b*B-c*C-half)+2.*a*b*G)+bx*dg+g*dx+b*dy;
    z[4]=bx*dn-.5*n*K*(tau-half);
    Jet i2=inv(det),xx=b*i2,xy=0.-g*i2,yy=a*i2,zz=inv(c);
    Jet tr=xx*da+2.*xy*dg+yy*db+zz*dc;
    Jet ax=xx*da+xy*dg, ay=xx*dg+xy*db;
    Jet gamx=xx*(ax-.5*tr)+xy*ay,gamy=xy*(ax-.5*tr)+yy*ay;
    z[5]=bx*dx+n*n*gamx-n*xx*dn-n*n*K*(xx*r+xy*t);
    z[6]=bx*dy+n*n*gamy-n*xy*dn-n*n*K*(xy*r+yy*t);
    return z;
}
inline Row multiply(const Mat& P,const Row& a){
    Row z{};for(int i=0;i<N;++i)for(int j=0;j<N;++j)z[i]+=P[i][j]*a[j];return z;
}
inline double euclid(const Row& a){
    I q{};
    for(int j=0;j<N;++j)q+=I(a[j].mag())*a[j].mag()*(j==3?.5:1.);
    return q.u==0 ? 0. : isqrt(I(q.u)).u;
}
inline I strict_intersection(I a,I b){return {std::max(a.l,b.l),std::min(a.u,b.u)};}
inline void step(const Row& X,const Row& p0,const Row& d0,Row& M,
                 const Row& u,const Mat& P,I k2,double radius,int kind) {
    // All candidates satisfy m=x+t F(m,p,d); p=p0+dp, d=d0+dd.
    // dp and dd independently fit Frobenius balls with radius beta/2.
    Row p=p0,d=d0; const I pm(-radius,radius);
    if(kind==1)for(int i=0;i<N;++i){p[i]+=pm*(i==3?.708:1.);d[i]+=pm*(i==3?.708:1.);}
    Vec ref=field(u,p0,d0),over=field(M,p,d);
    Row f{};
    for(int i=0;i<N;++i)f[i]=X[i]-u[i]+k2*ref[i].v;
    Row residual=multiply(P,f);
    Mat B{};
    for(int i=0;i<N;++i)for(int j=0;j<N;++j){
        B[i][j]=I(i==j?1.:0.)-P[i][j];
        for(int l=0;l<N;++l)B[i][j]+=k2*P[i][l]*over[l].d[j];
    }
    const Row& a=(kind==1?u:M);
    Mat U{},V{};
    for(int j=0;j<N;++j){
        Row e{};e[j]=1.;
        Vec linp=field(a,e,{}),lind=field(a,{},e);
        for(int i=0;i<N;++i)for(int l=0;l<N;++l){
            U[i][j]+=P[i][l]*linp[l].v;
            V[i][j]+=P[i][l]*lind[l].v;
        }
    }
    for(int i=0;i<N;++i){
        I rem=residual[i]+k2*pm*(I(euclid(U[i]))+euclid(V[i]));
        for(int j=0;j<N;++j)rem+=B[i][j]*(M[j]-u[j]);
        M[i]=strict_intersection(M[i],u[i]+rem);
    }
}
}
