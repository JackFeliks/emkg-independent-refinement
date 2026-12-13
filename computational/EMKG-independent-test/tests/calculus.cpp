#include "../lattice.hpp"
#include <iostream>
#include <iomanip>
#include <stdexcept>
using namespace emkg;
double pair_with_gradient(const State& f, const State& w){
    double sum=0;
    for(int i=0;i<int(f.size());i+=D)for(int j=0;j<11;j++)
        sum+=(j==3?2.:1.)*(f[i+j]*w[i+j+11]-f[i+j+11]*w[i+j]);
    return sum;
}
int main(){
    constexpr int L=17;
    State x(L*D), w(L*D), f, jac;
    for(int i=0;i<D*L;i++){
        int j=i%D;
        x[i]=.08*std::sin(.743*i+.013*i*i)+(j<3 || j==4 || j==9);
        w[i]=std::cos(.83*i+.003*i*i);
    }
    field(x,f,&jac);
    if(std::abs(pair_with_gradient(f,f))>1.e-12)throw std::runtime_error("pairing");
    State v(x.size());
    for(int i=0;i<L;i++)for(int j=0;j<D;j++)
        for(int s=0;s<5;s++)for(int k=0;k<D;k++)
            v[D*i+j]+=jac[((5*i+s)*D+j)*D+k]*w[D*((i+L+s-2)%L)+k];
    const double d=pair_with_gradient(f,w);
    double last=1;
    for(double h:{.001,.0001,.00001,.000001}){
        State a=x,b=x,fa,fb;
        for(int i=0;i<L*D;i++){a[i]+=h*w[i]; b[i]-=h*w[i];}
        double ha=field(a,fa),hb=field(b,fb);
        double e=std::abs((ha-hb)/(2*h)-d), r=0;
        for(int i=0;i<L*D;i++)
            r=std::max(r,std::abs((fa[i]-fb[i])/(2*h)-v[i]));
        std::cout<<std::setprecision(7)<<"h="<<h<<" directional energy error="<<e
                 <<" max directional RHS error="<<r<<"\n";
        if(!std::isfinite(e+r) || (h>5e-6 && e+r>last*.05))
            throw std::runtime_error("central differences");
        last=e+r;
    }
    if(last>1e-7) throw std::runtime_error("derivative accuracy");
    std::cout<<"PASS periodic Hamiltonian gradient and Jacobian\n";
}
