#pragma once
#include "interval.hpp"
#include <vector>
#include <array>
namespace emkg{
inline I plusclip(I a,I b){return {std::max(a.l,b.l),std::min(a.u,b.u)};}
inline void capgravity(const State& X,State& Y,I t,int iterations) {
    const int L=int(X.size())/22;
    const I halfh=tauInterval/I(L)*2;
    for(int pass=0;pass<iterations;++pass){
      for(int i=0;i<L;++i){
        auto x=&X[22*i];auto y=&Y[22*i];
        auto l=&X[22*((i+L-1)%L)];auto r=&X[22*((i+1)%L)];
        auto yl=&Y[22*((i+L-1)%L)];auto yr=&Y[22*((i+1)%L)];
        auto mid=[&](int j){return (x[j]+y[j])*.5;};
        auto der=[&](int j){
            I base=(r[j]-l[j])/halfh;
            I frombox=(base+(yr[j]-yl[j])/halfh)*.5;
            return frombox;
        };
        I a=mid(0),b=mid(1),c=mid(2),d=mid(3),N=mid(4),bx=mid(5);
        I A=mid(11),B=mid(12),C=mid(13),Dxy=mid(14),s=mid(15);
        I det=a*b-d*d;
        if(det.l<=0||std::min({a.l,c.l,N.l})<=0)continue;
        I K=N/isqrt(det*c);
        I Nhalf=N*.5*s;
        I tau=a*A+b*B+c*C+2.*d*Dxy;
        // Exact identities m = x + t (P m + R), i.e. (1-t P)m = x + t R.
        auto restrict=[&](int j,I P,I R){
            I m=mid(j);
            I q=plusclip(m,x[j]+t*(P*m+R));
            I denom=1.-t*P;
            if(denom.l>0||denom.u<0)q=plusclip(q,(x[j]+t*R)/denom);
            y[j]=plusclip(y[j],2.*q-x[j]);
        };
        restrict(0,K*(a*A+2.*d*Dxy-b*B-c*C-Nhalf)+2.*der(5),
                 2.*K*d*d*B+bx*der(0)+2.*d*der(6));
        restrict(1,K*(b*B+2.*d*Dxy-a*A-c*C-Nhalf),
                 2.*K*d*d*A+bx*der(1));
        restrict(2,K*(c*C-a*A-2.*d*Dxy-b*B-Nhalf),bx*der(2));
        restrict(3,K*(a*A+b*B-c*C-Nhalf)+der(5),
                 2.*K*a*b*Dxy+bx*der(3)+b*der(6));
        restrict(4,-.5*K*(tau-Nhalf),bx*der(4));
      }
    }
}
}
