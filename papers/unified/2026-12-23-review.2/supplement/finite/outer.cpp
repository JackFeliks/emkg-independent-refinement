#include "interval.hpp"
#include "build/interval_lattice.hpp"
#include "qclip.hpp"
using namespace emkg;
static void check(const State& M){
    for(size_t j=0;j<M.size();j+=D){
        I det=M[j]*M[j+1]-M[j+3]*M[j+3];
        if(std::min({M[j].l,M[j+2].l,det.l,M[j+4].l})<=0)
          throw std::domain_error("midpoint chart coefficients");
    }
}
extern "C" int exclude(int L,const double* x,const double* old,double kl,double ku,double beta,
                     double* endpts,int given,int sweeps,double* Jout) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L<8||L>8192||kl<=0||ku<kl||beta<=0||sweeps<0)return 2;
    I k(kl,ku);
    const int n=D*L;
    State X(n),Y(n),M(n),f,J;
    for(int i=0;i<n;++i){
        if(!(old[i]>=0))return 3;
        X[i]=I(x[i])+I(-old[i],old[i]);
        // xy enters the squared Frobenius norm twice. 0.708 is strictly above 1/sqrt(2).
        I gap(-beta,beta);
        if(i%D==3 || i%D==14)gap=gap*.708;
        Y[i]=X[i]+gap;
        if(given)Y[i]=plusclip(Y[i],I(endpts[2*i],endpts[2*i+1]));
    }
    if(sweeps>0)capgravity(X,Y,k*.5,24);
    for(int it=0;it<sweeps;++it){
        capgravity(X,Y,k*.5,2);
        for(int i=0;i<n;++i)M[i]=(X[i]+Y[i])*.5;
        check(M);
        field(M,f);
        for(int i=0;i<n;++i)Y[i]=plusclip(Y[i],X[i]+k*f[i]);
    }
    for(int i=0;i<n;++i)M[i]=(X[i]+Y[i])*.5;
    check(M);
    field(M,f,&J);
    for(size_t i=0;i<J.size();++i){Jout[2*i]=J[i].l;Jout[2*i+1]=J[i].u;}
    for(int i=0;i<n;++i){endpts[2*i]=Y[i].l;endpts[2*i+1]=Y[i].u;}
    return 0;
} catch(const std::exception&){return 4;}
