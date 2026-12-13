// Outer narrowing for all possible jump-admissible roots at the same input.
// Only midpoint differentiability is used here. Existence is checked separately.
#include "interval.hpp"
#include "build/interval_lattice.hpp"
using namespace emkg;
extern "C" int narrow(int L,const double* x,const double* old,const double* w,
                      double kl,double ku,double beta,int cap,double* result) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L<8 || L>100000 || !(kl>0 && kl<=ku && beta>0 && cap>0))return 2;
    I k(kl,ku);
    int n=D*L;
    State X(n),Y(n),M(n),f,J;
    for(int i=0;i<n;++i){
        if(!(w[i%D]>0 && old[i]>=0))return 3;
        X[i]=I(x[i])+I(-old[i],old[i]);
        Y[i]=X[i]+I(-beta,beta);
    }
    for(int t=0;t<cap;++t){
        for(int i=0;i<n;++i)M[i]=(X[i]+Y[i])*.5;
        for(int i=0;i<n;i+=D){
            I det=M[i]*M[i+1]-M[i+3]*M[i+3];
            if(std::min({M[i].l,det.l,M[i+2].l,M[i+4].l})<=0)return 4;
        }
        // Every possible root remains in Y after intersection with X+k f(M).
        field(M,f);
        double width=0;
        bool changed=false;
        for(int i=0;i<n;++i){
            I z=X[i]+k*f[i];
            double a=std::max(Y[i].l,z.l),b=std::min(Y[i].u,z.u);
            if(a>b)return 7;
            changed=changed || a>Y[i].l || b<Y[i].u;
            Y[i]=I(a,b);
            width=std::max(width,(I(b)-a).u);
        }
        result[1]=t+1;
        result[2]=width;
        if(!changed || width<1e-8)break;
    }
    for(int i=0;i<n;++i)M[i]=(X[i]+Y[i])*.5;
    field(M,f,&J);
    double q=0;
    for(int row=0;row<n;++row){
        I a{};
        for(int j=0;j<5;++j)for(int col=0;col<D;++col)
            a+=I(J[((row/D*5+j)*D+row%D)*D+col].mag())*w[col];
        q=std::max(q,(a*k*.5/w[row%D]).u);
    }
    result[0]=q;
    return 0;
} catch(const std::exception&){return 4;}
