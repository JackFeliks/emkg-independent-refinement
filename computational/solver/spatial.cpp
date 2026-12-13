#include "interval.hpp"
#include "build/interval_lattice.hpp"
using namespace emkg;
static void check_box(const State& x){
    for(size_t j=0;j<x.size();j+=D){
        const I* a=&x[j];
        I det=a[0]*a[1]-a[3]*a[3];
        I tm=a[4]*a[4]-(a[0]*a[5]*a[5]+2.*a[3]*a[5]*a[6]+a[1]*a[6]*a[6]);
        if(std::min({a[0].l,det.l,a[2].l,a[4].l,tm.l})<=0)
            throw std::domain_error("chart");
    }
}
// Return upper bounds on defect and contraction using point residual
// and the five block diagonals over the entire midpoint box.
extern "C" int bounds(int L,const double* x,const double* y,const double* w,
    double e,double r,double kl,double ku,double* result) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L<8 || L>100000 || !(kl>0 && kl<=ku && e>=0 && r>0))return 2;
    I k(kl,ku);
    int n=D*L;
    State X(n),Y(n),m(n),M(n),f,J;
    for(int i=0;i<n;++i){
        if(!(w[i%D]>0))return 3;
        X[i]=I(x[i])+I(-e,e)*w[i%D];
        Y[i]=I(y[i])+I(-r,r)*w[i%D];
        M[i]=(X[i]+Y[i])*.5;
        m[i]=(I(x[i])+I(y[i]))*.5;
    }
    check_box(X);check_box(Y);check_box(M);
    field(m,f);
    double d=0,q=0,raw=0;
    for(int i=0;i<n;++i){
        I a=I(y[i])-I(x[i])-k*f[i];
        d=std::max(d,(a/w[i%D]).mag());
        result[3+i]=a.mag();
    }
    field(M,f,&J);
    for(int i=0;i<L;++i)for(int j=0;j<D;++j){
        I weighted{},plain{};
        for(int b=0;b<5;++b)for(int c=0;c<D;++c){
            I a=J[((i*5+b)*D+j)*D+c].mag();
            plain+=a;
            weighted+=a*w[c];
        }
        q=std::max(q,(weighted*k*.5/w[j]).u);
        result[3+n+i*D+j]=(weighted*k*.5).u;
        raw=std::max(raw,(plain*k*.5).u);
    }
    result[0]=d;result[1]=q;result[2]=raw;
    return 0;
} catch(const std::exception&){return 4;}

// Diagonal radii: bound each component with the same Jacobian enclosure on
// a larger fixed tube. The floating-point search is untrusted. A final
// outward interval check on every row is required even if it stagnates.
extern "C" int radii(int L,const double* x,const double* y,const double* w,
    const double* old,double outer,double kl,double ku,double* result) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L<8 || L>100000 || !(kl>0 && kl<=ku && outer>0))return 2;
    I k(kl,ku);
    int n=D*L;
    State X(n),Y(n),m(n),M(n),f,J;
    for(int i=0;i<n;++i){
        if(!(w[i%D]>0 && old[i]>=0))return 3;
        X[i]=I(x[i])+I(-old[i],old[i]);
        Y[i]=I(y[i])+I(-outer,outer)*w[i%D];
        M[i]=(X[i]+Y[i])*.5;
        m[i]=(I(x[i])+I(y[i]))*.5;
    }
    check_box(X);check_box(Y);check_box(M);
    field(m,f);
    std::vector<double> forcing(n),u(n),v(n);
    for(int i=0;i<n;++i)forcing[i]=(I(y[i])-I(x[i])-k*f[i]).mag();
    field(M,f,&J);
    struct PairBound{int col; double value;};
    std::vector<std::vector<PairBound>> B(n);
    for(int i=0;i<L;++i)for(int j=0;j<D;++j){
        int row=i*D+j;
        I a=forcing[row];
        for(int b=0;b<5;++b)for(int c=0;c<D;++c){
            int col=((i+b-2+L)%L)*D+c;
            I g=J[((i*5+b)*D+j)*D+c]*k*.5;
            if(!g.zero()) B[row].push_back({col,g.mag()});
            a+=I((g+I(col==row?1.:0.)).mag())*old[col];
        }
        forcing[row]=a.u;
        u[row]=a.u+1e-25;
    }
    // Try positive supersolutions for a + B u <= u.
    for(int it=0;it<160;++it){
        double worst=0;
        for(int j=0;j<n;++j){
            double t=forcing[j];
            for(auto p:B[j])t+=p.value*u[p.col];
            v[j]=t*1.001+1e-25;
            if(!(v[j]<=outer*w[j%D]))return 5;
            worst=std::max(worst,t/u[j]);
        }
        if(worst<.99999){
            double q=0,r=0;
            bool valid=true;
            for(int j=0;j<n;++j){
                I b{};
                for(auto p:B[j])b+=I(p.value)*u[p.col];
                if((b+I(forcing[j])).u>u[j] || u[j]>(I(outer)*w[j%D]).l)valid=false;
                q=std::max(q,(b/u[j]).u);
                r=std::max(r,(I(u[j])/w[j%D]).u);
            }
            if(valid && q<1){
                result[0]=q;result[1]=r;result[2]=it;
                std::copy(u.begin(),u.end(),result+3);
                return 0;
            }
        }
        u.swap(v);
    }
    return 6;
} catch(const std::exception&){return 4;}

// Verified sparse preconditioning. A has a cyclic window of radius s.
// Compute C=I-A+A*G and H=2*A-I+C over the entire lattice, G=k*f'/2.
// Use the same weights in all rows and columns. No reliance on the quality of A.
static int verify_inverse(int L,int s,const double* x,const double* y,
    double e,double r,double kl,double ku,const double* A,const double* w,double* result,const double* old) try {
    volatile double sub=std::numeric_limits<double>::denorm_min();
    if(std::fegetround()!=FE_TONEAREST || sub*2==0 || sub==0)return 1;
    if(L<8 || L>100000 || s<0 || s>100 || 2*s+5>L || !(kl>0 && kl<=ku && e>=0 && r>0))return 2;
    I k(kl,ku);
    int n=D*L,width=D*(2*s+1);
    State X(n),Y(n),m(n),M(n),f,J,res(n);
    for(int i=0;i<n;++i){
        if(!(w[i%D]>0))return 3;
        if(old && !(old[i]>=0))return 3;
        X[i]=I(x[i])+(old ? I(-old[i],old[i]) : I(-e,e)*w[i%D]);Y[i]=I(y[i])+I(-r,r)*w[i%D];
        M[i]=(X[i]+Y[i])*.5;m[i]=(I(x[i])+I(y[i]))*.5;
    }
    check_box(X);check_box(Y);check_box(M);
    field(m,f);
    for(int i=0;i<n;++i)res[i]=I(y[i])-I(x[i])-k*f[i];
    field(M,f,&J);
    struct Entry{int offs; I g;};
    std::vector<std::vector<Entry>> G(n);
    for(int i=0;i<L;++i)for(int j=0;j<D;++j)
        for(int p=0;p<5;++p)for(int c=0;c<D;++c){
            I g=J[((i*5+p)*D+j)*D+c]*k*.5;
            if(!g.zero())G[i*D+j].push_back({D*p+c,g});
        }
    // With non-null old, keep one inequality per output, one unknown
    // radius per field. Sum absolute coefficients over all spatial offsets.
    std::vector<std::array<double,D>> C(old ? n : 0);
    std::vector<double> rhs(old ? n : 0);
    double q=0,d=0,b=0;
    for(int row=0;row<n;++row){
        State product(width+4*D);
        I defect{};
        const double* a=A+size_t(row)*width;
        int first=(row/D-s+L)%L;
        for(int j=0;j<width;++j){
            int pos=(D*first+j)%n;
            I z=a[j];
            if(z.zero())continue;
            defect+=z*res[pos];
            for(auto entry:G[pos])product[(j/D)*D+entry.offs]+=z*entry.g;
        }
        I cs{},hs{},sums[D]{},force(defect.mag());
        for(int j=0;j<width+4*D;++j){
            I z=(j>=2*D && j<width+2*D)?a[j-2*D]:0.;
            I id=(j==D*(s+2)+row%D)?1.:0.;
            I c=id-z+product[j];
            if(old){
                const int col=(D*(first+L-2)+j)%n;
                sums[j%D]+=I(c.mag());
                force+=I((z+product[j]).mag())*old[col];
            }
            cs+=I(c.mag())*w[j%D];hs+=I((z+product[j]).mag())*w[j%D];
        }
        if(old){
            rhs[row]=force.u;
            for(int j=0;j<D;++j)C[row][j]=sums[j].u;
        }
        q=std::max(q,(cs/w[row%D]).u);b=std::max(b,(hs/w[row%D]).u);d=std::max(d,(defect/w[row%D]).mag());
    }
    result[0]=q;result[1]=b;result[2]=d;
    if(old){
        double u[D]={};
        for(int i=0;i<n;++i)u[i%D]=std::max(u[i%D],rhs[i]+1e-25);
        for(int it=0;it<160;++it){
            double v[D]={},worst=0;
            for(int i=0;i<n;++i){
                double t=rhs[i];
                for(int j=0;j<D;++j)t+=C[i][j]*u[j];
                v[i%D]=std::max(v[i%D],1.001*t+1e-25);
                if(!(t<=r*w[i%D]))return 5;
                worst=std::max(worst,t/u[i%D]);
            }
            if(worst<.99999){
                bool ok=true;
                double gamma=0,out=0;
                for(int i=0;i<n;++i){
                    I t{};
                    for(int j=0;j<D;++j)t+=I(C[i][j])*u[j];
                    if((t+I(rhs[i])).u>u[i%D] || u[i%D]>(I(r)*w[i%D]).l)ok=false;
                    gamma=std::max(gamma,(t/u[i%D]).u);
                    out=std::max(out,(I(u[i%D])/w[i%D]).u);
                }
                if(ok && gamma<1){
                    result[3]=gamma;result[4]=out;result[5]=it;
                    std::copy(u,u+D,result+6);
                    return 0;
                }
            }
            std::copy(v,v+D,u);
        }
        return 6;
    }
    return 0;
} catch(const std::exception&){return 4;}

extern "C" int precondition(int L,int s,const double* x,const double* y,
    double e,double r,double kl,double ku,const double* A,const double* w,double* result) {
    return verify_inverse(L,s,x,y,e,r,kl,ku,A,w,result,nullptr);
}
extern "C" int field_boxes(int L,int s,const double* x,const double* y,
    double r,double kl,double ku,const double* A,const double* w,double* result,const double* old) {
    return verify_inverse(L,s,x,y,0,r,kl,ku,A,w,result,old);
}
