#pragma once
#include "jets.hpp"
#include <array>
namespace emkg {
using jet::V;
constexpr int D=22;
using State=std::vector<double>;
struct Mat {V a[3][3]{};
    V* operator[](int i){return a[i];}
    const V* operator[](int i)const{return a[i];}
};
inline Mat sym(const V* s){
    Mat m;
    for(int i=0;i<3;i++)m[i][i]=s[i];
    m[0][1]=m[1][0]=s[3];
    return m;
}
inline Mat product(const Mat& a,const Mat& b){
    Mat c;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)
        for(int k=0;k<3;k++) c[i][j]+=a[i][k]*b[k][j];
    return c;
}
inline V trace(const Mat& a){return a[0][0]+a[1][1]+a[2][2];}
inline V trSquare(const Mat& a){
    return sq(a[0][0])+sq(a[1][1])+sq(a[2][2])+2.*a[0][1]*a[1][0];
}
inline V bilinear(const Mat& m,V a,V b){
    return m[0][0]*sq(a)+2.*m[0][1]*a*b+m[1][1]*sq(b);
}
struct Pair {V r,i;};
inline V inner(Pair a,Pair b){return a.r*b.r+a.i*b.i;}
inline Pair transported(V angle,Pair f,Pair g,double step){
    auto s=sin(angle),c=cos(angle);
    return {(1/step)*(c*g.r-s*g.i-f.r),(1/step)*(s*g.r+c*g.i-f.i)};
}
// Every component is a physical tensor entry. The 2 on the xy pair
// therefore enters the symplectic matrix. z-odd variables are zero.
inline V local(const V *l,const V *u,const V *r,double h,double repair){
    const double d=0.5/h;
    V y[7],z[7];
    for(int a=0;a<7;a++){
        y[a]=d*(r[a]-l[a]);
        z[a]=d*((r[a]-u[a])+(l[a]-u[a]));
    }
    const Mat q=sym(u),P=sym(u+11),qx=sym(y),qz=sym(z);
    V det2=u[0]*u[1]-sq(u[3]),inv2=reciprocal(det2);
    V v=root(det2*u[2]),iv=reciprocal(v);
    Mat Q;
    Q[0][0]=u[1]*inv2; Q[1][1]=u[0]*inv2;
    Q[0][1]=Q[1][0]=(-1.)*u[3]*inv2; Q[2][2]=reciprocal(u[2]);
    V N=u[4],bx=u[5],by=u[6],s=u[15],rx=u[16],ry=u[17];
    Mat qp=product(q,P), U=product(Q,qz), B=product(Q,qx), BQ=product(B,Q);
    V tau=trace(qp);
    V kin=N*iv*(trSquare(qp)-0.5*sq(tau));
    // -N sqrt(q) R, after integration by parts on the period cube.
    Mat Gamma[3]; V traceGamma[3]{}, contracted[3]{};
    for(int k=0;k<3;k++)for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        V t{};
        for(int m=0;m<3;m++){
            V a{};
            if(!i) a+=qx[m][j];
            if(!j) a+=qx[m][i];
            if(!m) a=a-qx[i][j];
            t+=Q[k][m]*a;
        }
        Gamma[k][i][j]=0.5*t;
        if(k==j) traceGamma[i]+=Gamma[k][i][j];
        contracted[k]+=Q[i][j]*Gamma[k][i][j];
    }
    V curv{}, Lie{};
    V coeff=y[4]+0.5*N*trace(B);
    for(int i=0;i<3;i++)for(int j=0;j<3;j++){
        V dS=v*(coeff*Q[i][j]-N*BQ[i][j]);
        curv+=dS*(Gamma[0][i][j]-(j==0?traceGamma[i]:V{}));
        V quad{};
        for(int k=0;k<3;k++)for(int m=0;m<3;m++)
            quad+=Gamma[k][k][m]*Gamma[m][i][j]-Gamma[k][j][m]*Gamma[m][i][k];
        curv=curv-N*v*Q[i][j]*quad;
        Lie+=P[i][j]*bx*qx[i][j];
        if(!i) Lie+=2.*P[i][j]*(q[0][j]*y[5]+q[1][j]*y[6]);
    }
    V driver=s*(bx*y[4]-0.5*sq(N)*iv*tau+0.125*sq(N)*N*iv*s)
        +rx*(bx*y[5]+sq(N)*contracted[0]-N*Q[0][0]*y[4])
        +ry*(bx*y[6]+sq(N)*contracted[1]-N*Q[1][0]*y[4])
        -0.5*sq(N)*N*iv*bilinear(Q,rx,ry);
    V R=0.5*v*Q[0][0]*(N*(0.5*trSquare(U)-0.25*sq(trace(U)))-trace(U)*z[4]
        +(sq(z[4])-bilinear(q,z[5],z[6]))*reciprocal(N));
    V H=kin+curv+Lie+driver+repair*R;
    // Matter from both orientations, e = 2, mass = 1. The y links form
    // loops in the translation-invariant transverse direction, W_y != 0.
    Pair phi{u[9],u[10]}, p{u[20],u[21]};
    for(int sign : {-1,1}){
        double step=sign*h;
        const V* near=sign==1?r:l;
        const V* edge=sign==1?u:l;
        V Ex=edge[18],Ey=u[19];
        Pair Wx=transported(2.*step*edge[7],phi,{near[9],near[10]},step);
        Pair Wy=transported(2.*step*u[8],phi,phi,step);
        V F=(0.5/(h*h))*sin(2.*step*(near[8]-u[8]));
        V scalar=Q[0][0]*inner(Wx,Wx)+2.*Q[0][1]*inner(Wx,Wy)+Q[1][1]*inner(Wy,Wy);
        V matter=0.5*N*(iv*(bilinear(q,Ex,Ey)+inner(p,p))
             +v*(inv2*sq(F)+scalar+inner(phi,phi)))
             +bx*(Ey*F+inner(p,Wx))+by*(inner(p,Wy)-Ex*F);
        H+=0.5*matter;
    }
    return H;
}
struct Key {int offset,col;};
inline const std::array<Key,jet::W> keys=[](){
    std::array<Key,jet::W> a{};int p=0;
    for(int j=0;j<D;j++) a[p++]={0,j};
    for(int j : {0,1,2,3,4,5,6,7,8,9,10,18}) a[p++]={-1,j};
    for(int j : {0,1,2,3,4,5,6,8,9,10}) a[p++]={1,j};
    return a;
}();
// Return the unweighted Hamiltonian. Accumulate canonical vector field
// and, on request, its Jacobian in 5 block diagonals per grid point.
inline double slice(int first,int count,const State& x,State& f,State* jac=nullptr,double repair=1){
    const int L=int(x.size())/D;
    if(L<8 || int(x.size())!=D*L) throw std::invalid_argument("lattice size");
    const double h=2*std::acos(-1.)/L;
    double H=0;
    f.assign(count*D,0);
    if(jac)jac->assign(count*5*D*D,0.);
    auto& t=jet::tape;
    for(int i=0;i<L;i++){
        const int rel=(i+L-first)%L;
        if(rel>count && rel!=L-1)continue;
        int nb[3]={(i+L-1)%L,i,(i+1)%L};
        V a[3][D]{};
        t.clear();
        for(auto key:keys){
            int s=key.offset+1;
            a[s][key.col]=V::leaf(x[D*nb[s]+key.col]);
        }
        auto site=local(a[0],a[1],a[2],h,repair);
        H+=site.val();
        t.differentiate(site.id,jac!=nullptr);
        for(int j=0;j<jet::W;j++){
            const auto key=keys[j];
            int pos=(nb[key.offset+1]+L-first)%L, row=(key.col+11)%22;
            double mult=(key.col<11?-1.:1.)*(key.col%11==3?0.5:1.);
            if(pos>=count) continue;
            f[D*pos+row]+=mult*t.bar[j+1];
            if(jac)for(int k=0;k<jet::W;k++){
                const auto c=keys[k];
                int idx=((pos*5+2+c.offset-key.offset)*D+row)*D+c.col;
                (*jac)[idx]+=mult*t.dual[j+1].d[k];
            }
        }
    }
    return H;
}
} // namespace emkg
