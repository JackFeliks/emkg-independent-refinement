#include "bandsolve.hpp"
#include "lattice.hpp"
#include <fstream>
#include <iostream>
#include <iomanip>
#include <limits>
#include <cmath>
#include <string>
using namespace emkg;

double norm(const State& x){
    double b=0;
    for(double v:x){
        if(!std::isfinite(v)) throw std::runtime_error("nonfinite state");
        b=std::max(b,std::abs(v));
    }
    return b;
}
void check(const State& x){
    norm(x);
    for(size_t j=0;j<x.size();j+=D){
        if(!(x[j]>0 && x[j+1]*x[j]>x[j+3]*x[j+3] && x[j+2]>0 && x[j+4]>0))
            throw std::runtime_error("invalid metric or lapse");
    }
}
void save(std::ofstream& out,const State& y){
    out.write(reinterpret_cast<const char*>(y.data()),y.size()*sizeof(double));
    if(!out) throw std::runtime_error("snapshot write");
}
int main(int argc,char** argv) try {
    if(argc!=9) throw std::invalid_argument("solver L N T input.bin output.bin tol repair refresh");
    int L=std::stoi(argv[1]), N=std::stoi(argv[2]),refresh=std::stoi(argv[8]);
    double T=std::stod(argv[3]),k=T/N,h=2*std::acos(-1.)/L;
    double tol=std::stod(argv[6]),repair=std::stod(argv[7]);
    if(!(L>=8 && N>0 && T>0 && tol>0 && refresh>0))throw std::invalid_argument("parameters");
    State x(L*D),start,mid(x.size()),rhs,A,dx(x.size());
    std::ifstream in(argv[4],std::ios::binary);
    in.read(reinterpret_cast<char*>(x.data()),x.size()*sizeof(double));
    if(!in || in.peek()!=EOF)throw std::runtime_error("input size");
    check(x);
    std::ofstream out(argv[5],std::ios::binary);
    std::cout<<std::setprecision(17);
    const double roundoff=std::numeric_limits<double>::epsilon();
    const double target=tol+8*roundoff*(1+k/(h*h));
    field(x,start,nullptr,repair);
    save(out,start);
    save(out,x);
    std::cout<<"step,iterations,factors,residual,tolerance,last_correction,mid_H_per_site\n";
    for(int it=0;it<N;it++){
        // Solve for the endpoint increment. Start at the current state,
        // never using the reference solution or future grid levels.
        EMKGBandLU lu;
        int nLU=0;
        State step(x.size(),0);
        double prev=1e300, delta=0;
        bool ok=false;
        for(int iter=0;iter<=18;iter++){
            for(size_t j=0;j<x.size();j++)mid[j]=x[j]+0.5*step[j];
            check(mid);
            bool refactor=(iter%refresh==0);
            double H=field(mid,rhs,refactor?&A:nullptr,repair);
            for(size_t j=0;j<x.size();j++)dx[j]=k*rhs[j]-step[j];
            double res=norm(dx);
            if(res<=target && iter>=1){
                for(size_t j=0;j<x.size();j++)x[j]+=step[j];
                check(x);save(out,x);
                std::cout<<it+1<<","<<iter<<","<<nLU<<","<<res<<","<<target<<","<<delta<<","<<H/L<<"\n";
                ok=true;
                break;
            }
            if(refactor || res>prev*0.8){
                if(!refactor) field(mid,rhs,&A,repair);
                for(double& entry:A)entry*=(-0.5*k);
                for(int i=0;i<L;i++)for(int j=0;j<D;j++)
                    A[((i*5+2)*D+j)*D+j]+=1;
                if(lu.factor(L,A.data()))throw std::runtime_error("singular midpoint Jacobian");
                nLU++;
            }
            if(lu.solve(dx.data()))throw std::runtime_error("linear solve");
            delta=norm(dx);
            for(size_t j=0;j<x.size();j++)step[j]+=dx[j];
            prev=res;
        }
        if(!ok) throw std::runtime_error("iteration cap, step "+std::to_string(it+1));
    }
    return 0;
} catch(const std::exception& e){ std::cerr<<e.what()<<"\n";return 1; }
