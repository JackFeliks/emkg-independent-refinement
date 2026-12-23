#include "interval.hpp"
#include "build/interval_lattice.hpp"
#include "qclip.hpp"
using namespace emkg;
// For fixed X and exact endpoints y*,y, set d=y-y*. Then
// d=[I-A + A (k/2) integral_0^1 J((X+y*+s d)/2) ds] d.
// No assumption on the computed, finite, binary64 matrix A enters the proof.
extern "C" int integrated(int L,const double* x,const double* old,double kl,double ku,
                          const double* small,const double* outer,const double* A,int pieces,
                          double* C,double* jdata) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L!=32 || !(kl>0&&ku>=kl&&pieces>0&&pieces<=512))return 2;
    const int n=D*L;
    State X(n),E(n),Y(n),M(n),f,J,avg(n*5*D);
    for(int i=0;i<n;++i){
        if(!(old[i]>=0))return 3;
        X[i]=I(x[i])+I(-old[i],old[i]);
        E[i]=I(small[2*i],small[2*i+1]);
        Y[i]=I(outer[2*i],outer[2*i+1]);
    }
    for(int r=0;r<pieces;++r){
        I lambda=I(r,r+1)/I(pieces);
        for(int i=0;i<n;++i){
            I Z=E[i]+lambda*(Y[i]-E[i]);
            M[i]=(X[i]+Z)*.5;
        }
        for(int i=0;i<n;i+=D){
            I det=M[i]*M[i+1]-M[i+3]*M[i+3];
            if(std::min({M[i].l,det.l,M[i+2].l,M[i+4].l})<=0)return 4;
        }
        field(M,f,&J);
        if(J.size()!=avg.size())return 5;
        for(size_t j=0;j<J.size();++j)avg[j]+=J[j];
    }
    for(size_t j=0;j<avg.size();++j){
        avg[j]=avg[j]*I(kl,ku)*.5/I(pieces);
        jdata[2*j]=avg[j].l;jdata[2*j+1]=avg[j].u;
    }
    struct Term{int col;I val;};
    std::vector<std::vector<Term>> rows(n);
    for(int a=0;a<L;++a)for(int b=0;b<5;++b)for(int i=0;i<D;++i)for(int j=0;j<D;++j){
        I w=avg[((a*5+b)*D+i)*D+j];
        if(!w.zero())rows[a*D+i].push_back({((a+b+L-2)%L)*D+j,w});
    }
    State row(n);
    for(int r=0;r<n;++r){
        const double* weights=A+r*n;
        for(int j=0;j<n;++j)row[j]=I(r==j?1.:0.)-I(weights[j]);
        for(int a=0;a<n;++a)if(weights[a]!=0.)
          for(auto p:rows[a])row[p.col]+=I(weights[a])*p.val;
        for(int j=0;j<n;++j)C[r*n+j]=row[j].mag();
    }
    return 0;
} catch(const std::exception&){return 6;}
// Use d<=C d repeatedly. Arithmetic is outward, including zero and subnormals.
extern "C" int tighten(int n,const double* small,double* outer,const double* C,int count) try {
    if(n!=704||count<0||std::fegetround()!=FE_TONEAREST)return 1;
    std::vector<double> bound(n),out(n);
    for(int j=0;j<n;++j)bound[j]=(I(outer[2*j],outer[2*j+1])-I(small[2*j],small[2*j+1])).mag();
    for(int it=0;it<count;++it){
        for(int i=0;i<n;++i){
            I a{};
            for(int j=0;j<n;++j){
                if(!(C[i*n+j]>=0))return 2;
                a+=I(C[i*n+j])*bound[j];
            }
            out[i]=std::min(bound[i],a.u);
        }
        bound.swap(out);
    }
    for(int i=0;i<n;++i){
        I z=I(small[2*i],small[2*i+1])+I(-bound[i],bound[i]);
        z=plusclip(z,I(outer[2*i],outer[2*i+1]));
        outer[2*i]=z.l;outer[2*i+1]=z.u;
    }
    return 0;
} catch(const std::exception&){return 3;}
