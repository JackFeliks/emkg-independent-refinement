// Small independent indexing control. Expose intervals BEFORE multiplying by A.
#include "interval.hpp"
#include "build/interval_lattice.hpp"
using namespace emkg;
extern "C" int probe(int L,const double* x,const double* y,const double* old,
                     const double* w,double outer,double kl,double ku,double* R,double* G) try {
    if(L<8 || L>64)return 1;
    const I k(kl,ku);
    State m,M,f,J;
    for(int i=0;i<L*D;i++){
        m.push_back((I(x[i])+I(y[i]))*.5);
        I rad=(I(old[i])+I(w[i%D])*outer)*.5;
        M.push_back(m.back()+I(-rad.u,rad.u));
    }
    field(m,f);
    for(int i=0;i<L*D;i++){
        I r=I(y[i])-I(x[i])-k*f[i];
        R[2*i]=r.l;R[2*i+1]=r.u;
    }
    field(M,f,&J);
    for(size_t i=0;i<J.size();i++){
        I g=k*J[i]*.5;
        G[2*i]=g.l;G[2*i+1]=g.u;
    }
    return 0;
} catch(const std::exception&){return 2;}
