#include "qsystem.hpp"
using namespace gr;
extern "C" int config(int L,const double* x,const double* old,const double* ref,double kl,double ku,double beta,
                     double* bounds,const double* invs,int rep,double* info) try {
    if(std::fegetround()!=FE_TONEAREST || L<8 || kl<=0 || ku<kl || beta<=0 || rep<0)return 1;
    I t=I(kl,ku)*.5;
    for(int l=0;l<L;++l){
        int n=l*22;
        auto get=[&](int i){return I(x[i])+I(-old[i],old[i]);};
        Mat P{};Row X{},p0{},d0{},u{},M{};
        for(int i=0;i<N;++i){
            int a=n+i;
            X[i]=get(a);
            p0[i]=get(a+11);
            d0[i]=(get(22*((l+1)%L)+i)-get(22*((l+L-1)%L)+i))/(2.*tauInterval/I(L));
            u[i]=I(ref[a]);
            M[i]=(X[i]+I(bounds[2*a],bounds[2*a+1]))*.5;
            for(int j=0;j<N;++j)P[i][j]=I(invs[(l*N+i)*N+j]);
        }
        Vec z=field(u,p0,d0);
        for(int i=0;i<N;++i){
            info[(l*N+i)*(N+1)]=(z[i].v.l+z[i].v.u)*.5;
            for(int j=0;j<N;++j)info[(l*N+i)*(N+1)+j+1]=(z[i].d[j].l+z[i].d[j].u)*.5;
        }
        if(!rep)continue;
        // The hull is essential: the segment from u to the true m must be covered.
        for(int it=0;it<rep;++it){
            for(int i=0;i<N;++i)M[i]=I(std::min(M[i].l,u[i].l),std::max(M[i].u,u[i].u));
            // The interval hull covers the segment used in both expansions.
            I det=M[0]*M[1]-M[3]*M[3];
            if(!(M[0].l>0 && M[2].l>0 && det.l>0 && M[4].l>0))return 5;
            step(X,p0,d0,M,u,P,t,(I(beta)*.5).u,1+it%2);
        }
        for(int i=0;i<N;++i){
            int a=n+i;
            I y=strict_intersection(I(bounds[2*a],bounds[2*a+1]),2.*M[i]-X[i]);
            bounds[2*a]=y.l; bounds[2*a+1]=y.u;
        }
    }
    return 0;
} catch(const std::exception&){return 4;}
