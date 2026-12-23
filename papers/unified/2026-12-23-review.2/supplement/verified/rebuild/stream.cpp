#include <omp.h>
#include <cstdio>
#include <vector>
#include <array>
#include "limits.hpp"
#include "real.hpp"
#include "wide.hpp"
#include "pre.hpp"
using namespace emkg_iv;
#include "chart.hpp"
extern "C" __attribute__((visibility("default")))
int stream_step(int L,int s,const double *x,const double *y,double r,double kl,double ku,double k0,
                const double *w,double *result,const double *old,int chunk,double *saved) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L<8 || L>200000 || s<0 || s>100 || 2*s+5>L || !(kl>0&&kl<=ku&&r>0&&chunk>0))return 2;
    I k(kl,ku);
    const int n=D*L,width=D*(2*s+1);
    State X(n),Y(n),m(n),M(n);
    std::vector<double> mid(n);
    for(int i=0;i<n;++i){
        if(!(w[i%D]>0 && old[i]>=0))return 3;
        X[i]=I(x[i])+I(-old[i],old[i]);Y[i]=I(y[i])+I(-r,r)*w[i%D];
        M[i]=(X[i]+Y[i])*.5;m[i]=(I(x[i])+I(y[i]))*.5;
        mid[i]=.5*(x[i]+y[i]);
    }
    check_box(X);check_box(Y);check_box(M);
    X.clear(); X.shrink_to_fit();Y.clear(); Y.shrink_to_fit();
    double q=0,d=0,b=0;
    std::vector<std::array<double,D>> C(n);
    std::vector<double> rhs(n);
    int failed=0;
    chunk=std::min(chunk,L-2*s);
    #pragma omp parallel for schedule(dynamic,1) reduction(max:q,d,b,failed)
    for(int base=0;base<L;base+=chunk){
      try{
        int len=std::min(chunk,L-base), start=(base+L-s)%L, count=len+2*s;
        std::vector<double> F,raw;
        emkg::slice(start,count,mid,F,&raw);
        std::vector<double>A(size_t(len)*D*width);
        if(build_precond_banded(count,s,raw.data(),k0,A.data())){failed=8;continue;}
        State f,J,res(count*D);
        slice(start,count,m,f);
        for(int j=0;j<count*D;j++){int g=(start*D+j)%n;res[j]=I(y[g])-I(x[g])-k*f[j];}
        slice(start,count,M,f,&J);
        struct Entry{int offs;I g;};
        std::vector<std::vector<Entry>> G(count*D);
        for(int i=0;i<count;++i)for(int j=0;j<D;++j)
           for(int p=0;p<5;++p)for(int c=0;c<D;++c){
              I g=J[((i*5+p)*D+j)*D+c]*k*.5;
              if(!g.zero())G[i*D+j].push_back({D*p+c,g});
           }
        for(int local=0;local<len*D;local++){
          int row=base*D+local;
          State product(width+4*D);
          I defect{};
          const double *a=A.data()+size_t(local)*width;
          int first=(row/D-s+L)%L;
          for(int j=0;j<width;++j){
            int pos=(local/D)*D+j;
            I z=a[j];if(z.zero())continue;
            defect+=z*res[pos];
            for(auto entry:G[pos])product[(j/D)*D+entry.offs]+=z*entry.g;
          }
          I cs{},hs{},sums[D]{},force(defect.mag());
          for(int j=0;j<width+4*D;++j){
            I z=(j>=2*D && j<width+2*D)?a[j-2*D]:0.;
            I id=(j==D*(s+2)+row%D)?1.:0.;
            I c=id-z+product[j];
            const int col=(D*(first+L-2)+j)%n;
            sums[j%D]+=I(c.mag());
            force+=I((z+product[j]).mag())*old[col];
            cs+=I(c.mag())*w[j%D];hs+=I((z+product[j]).mag())*w[j%D];
          }
          rhs[row]=force.u;
          for(int j=0;j<D;++j)C[row][j]=sums[j].u;
          q=std::max(q,(cs/w[row%D]).u);b=std::max(b,(hs/w[row%D]).u);d=std::max(d,(defect/w[row%D]).mag());
        }
      }catch(const std::exception&){failed=4;}
    }
    if(failed)return failed;
    if(saved) for(int j=0;j<n;j++){
      std::copy(C[j].begin(),C[j].end(),saved+size_t(j)*23);saved[size_t(j)*23+22]=rhs[j];
    }
#include "contraction.inc"
} catch(const std::exception&){return 4;}
