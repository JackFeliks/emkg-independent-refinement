// Provide the existing Newton step as a pure proposal. No mutation of input.
#define main archived_solver_main
#include "solver.cpp"
#undef main
extern "C" int proposal(int L,const double *in,double k,int cap,double *y,double *stats) try {
    if(L<8 || L>800000 || !(k>0 && std::isfinite(k)))return 3;
    State x(in,in+L*D),mid(x.size()),rhs,A,dx(x.size());
    const double h=2*std::acos(-1.)/L,repair=1;
    const int refresh=4;
    const double target=3e-14+8*std::numeric_limits<double>::epsilon()*(1+k/(h*h));
    #include "build/newton.inc"
    return 1;
} catch(const std::runtime_error&){return 2;} catch(...){return 3;}

extern "C" int evaluate(int L,const double *in,double *out) try {
    if(L<8 || L>800000)return 3;
    State x(in,in+L*D),f;
    check(x);
    field(x,f);
    norm(f);
    std::copy(f.begin(),f.end(),out);
    return 0;
} catch(...){return 3;}
extern "C" int blocks(int L,const double *in,double *out) try {
    if(L<8 || L>100000)return 3;
    State x(in,in+L*D),f,J;
    check(x);field(x,f,&J);norm(J);
    std::copy(J.begin(),J.end(),out);
    return 0;
} catch(...){return 3;}
