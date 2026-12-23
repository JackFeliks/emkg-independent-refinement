"""Exact symbolic checks in a tiny rational Laurent polynomial ring."""
from fractions import Fraction as Q
from derive import derive

N=12
ZERO=(0,)*N
def lp(x):
    if isinstance(x,Laurent): return x
    assert isinstance(x,(int,Q))
    return Laurent({ZERO:Q(x)})

class Laurent:
    def __init__(self,x):
        self.items={i:Q(v) for i,v in x.items() if v}
    def __eq__(self,x): return self.items==lp(x).items
    def __neg__(self): return Laurent({i:-v for i,v in self.items.items()})
    def __add__(self,x):
        y=self.items.copy()
        for i,v in lp(x).items.items():
            y[i]=y.get(i,0)+v
        return Laurent(y)
    __radd__=__add__
    def __sub__(self,x): return self+(-x)
    def __rsub__(self,x): return x+(-self)
    def __mul__(self,x):
        y={}
        for i,u in self.items.items():
            for j,v in lp(x).items.items():
                k=tuple(a+b for a,b in zip(i,j))
                y[k]=y.get(k,0)+u*v
        return Laurent(y)
    __rmul__=__mul__
    def __pow__(self,n):
        if n<0:
            assert len(self.items)==1
            (m,v),=self.items.items()
            return Laurent({tuple(a*n for a in m):v**n})
        y=lp(1)
        for _ in range(n): y=y*self
        return y
    def __truediv__(self,x): return self*lp(x)**(-1)
    def __rtruediv__(self,x): return x*self**(-1)
    def diff(self,n):
        return Laurent({tuple(v-(i==n) for i,v in enumerate(m)):m[n]*c
                        for m,c in self.items.items() if m[n]})
    def subst(self,xs):
        v=lp(0)
        for m,c in self.items.items():
            term=lp(c)
            for i,n in enumerate(m):
                if n: term=term*lp(xs[i])**n
            v+=term
        return v

def variables(n):
    return [Laurent({tuple(int(i==j) for j in range(N)):1}) for i in range(n)]

def diag():
    *xs,al,s,phi,p=variables(10)
    r=xs[:3]
    q=[x*x for x in r]
    pi=xs[3:6]
    v=r[0]*r[1]*r[2]
    m=[u*w for u,w in zip(q,pi)]
    lam=sum(m)
    ham=3*al/v*(sum(x*x for x in m)-lam**2/2-al*s*lam/2+al**2*s**2/8)
    vp=al*p**2/(2*v)
    w=al*v*phi**2/8
    ham+=vp+w
    a=[3*(x+al*s/2)/v for x in m]
    theta=-sum(a)/2
    H=[x+theta for x in a]
    g=3*al**3*s/v
    K=al*v/3*(sum(x*x for x in H)-theta**2)
    U=v*g*g/(6*al**3)
    assert sum(H)==theta and ham==K+U+vp+w
    qdot=[ham.diff(j+3) for j in range(3)]
    pidot=[-ham.diff(j)/(2*r[j]) for j in range(3)]
    adot,sdot,phidot,pdot=ham.diff(7),-ham.diff(6),ham.diff(9),-ham.diff(8)
    for i in range(3):
        assert qdot[i]==2*al*q[i]*H[i]
        assert pidot[i]==(K+U+vp-w)/(2*q[i])-2*al*pi[i]*H[i]
    assert adot==al**2*theta+g
    assert sdot==-(K+3*U+vp+w)/al-s*al*theta
    assert phidot==al*p/v and pdot==-al*v*phi/4
    print('canonical derivatives 10/10; energy decomposition exact')
    return qdot+pidot+[adot,sdot,phidot,pdot]

def reduced():
    *b,z,v,al,d,q=variables(8)
    t=1+z**2/4
    S=sum(b)
    eta=d-S/2
    s=v*eta/(3*z*al)
    m=[v*(x-S/2-d)/(6*z) for x in b]
    a=[3*(x+al*s/2)/v for x in m]
    theta=-sum(a)/2
    H=[x+theta for x in a]
    g=3*al**3*s/v
    K=al*v/3*(sum(x*x for x in H)-theta**2)
    U=v*g*g/(6*al**3)
    phi_t=lp(2)
    p_t=-v*z/2
    vp2=al*p_t**2/(2*v)
    w2=al*v*phi_t**2/8
    assert [2*z*x for x in H]==b and 2*z*theta==S
    assert z/al**2*(al**2*theta+g)==d
    assert phi_t-2*t==z*p_t/v and p_t==-z*v*phi_t/4
    D=sum(x*x for x in b)-S**2
    assert z**2*K/(al*v)==D/12 and z**2*U/(al*v)==eta**2/6
    assert z**2*vp2/(al*v)==z**4/8 and z**2*w2/(al*v)==z**2/2
    sres=(s+z/al*((K+3*U)/al+s*al*theta))*t*t+z/al**2*(vp2+w2)
    assert sres*z*al/v==(D/12+eta**2/2+eta/3+eta*S/6)*t*t+z**2*t/2
    for i in range(3):
        # q here represents the i-th metric variable after multiplication by 6z q_i/v.
        pires=(m[i]+q/3-z/al*((K+U)/2-2*al*m[i]*H[i]))*t*t-z/al*(vp2-w2)/2
        expected=((1+b[i])*(b[i]-S/2-d)+2*z*q/v-D/4-eta**2/2)*t*t-3*z**2*(z**2-4)/8
        assert pires*6*z/v==expected
    for i,j in [(0,1),(0,2),(1,2)]:
        def term(x):
            return (1+x)*(x-S/2-d)
        assert ((term(b[i])-term(b[j]))*(1-b[i])*(1-b[j])+2*z/v*(b[i]-b[j])
                == (b[i]-b[j])*((1-d+b[i]+b[j]-S/2)*(1-b[i])*(1-b[j])+2*z/v))
    r,c=b[:2]
    S=2*r+c
    D=2*r*r+c*c-S*S
    left=(1+c)*(c-S/2-d)+(1-r)*(d-1-c/2)-D/4-(d-S/2)**2/2
    assert left==c*c/2-(d+c/2)**2/2-1
    assert Q(1,2)-1+3*Q(1,8)*4/8==-Q(5,16)
    print('reconstruction, scaled S and 3 momenta, differences, anisotropy cancellation exact')

def signed_algebra(data):
    b,d,z,X,k=variables(5)
    t=1+z*z/4
    S=3*b
    eta=d-S/2
    D=3*b*b-S*S
    A2=(b*b/4+(2*d+1)*b-d*d-2*d/3)*t*t-z*z*t
    V2=(d*d/2+2*d/3-3*d*b/4)*t*t+z*z*(z*z/4-Q(1,2))
    seq=(D/12+eta**2/2+eta/3+eta*S/6)*t*t+z*z*t/2
    qeq=((1+b)*(b-S/2-d)+2*z*X-D/4-eta**2/2)*t*t-3*z*z*(z*z-4)/8
    assert seq==-A2/2 and qeq==seq-2*(V2-z*X*t*t)
    a,c,e,q,r,s=(p.at(k,z) for p in data[:6])
    values=[1-X*X,1-k/(2*z),z,X,k]
    assert 48*z*z*A2.subst(values)==t*(a*X**4+c*X**2+e)
    assert 384*z*z*(V2-z*X*t*t).subst(values)==q*X*X+r*X+s
    print('isotropic identities and independent signed F,G normalization exact')

def cubic(field):
    c,rho=variables(2)
    midpoint=[1,1,1,-c/3,-c/3,-c/3,1,0,2*c,0]
    f=[x.subst(midpoint) for x in field]
    assert f==[c]*3+[-c*c/6]*3+[3*c/2,0,0,-c/2]
    # c=1/(1-u) equivalently u=1-1/c.
    u=1-1/c
    k=2*u/c
    delta=[2*u]*3+[-c*u/3]*3+[3*u,0,0,-u]
    assert [k*x for x in f]==delta
    q=1+rho
    pi=-c*(1+rho/2)/3
    phi=2*c
    p=-rho/2
    m=q*pi
    h8v=24*(3*m*m-(3*m)**2/2)+4*p**2+q**3*phi**2
    assert h8v==rho**2*(1-c*c*(1+rho)**2)
    assert h8v.subst([c,-u])==h8v.subst([c,0])==0
    assert h8v.subst([c,u])==-4*u**3*c**2
    assert h8v.subst([c,u])==-8*k**3*c**5/16
    # q and lapse squared jump coefficient times k^-2 = 21c^2/4 < 21.
    assert 3*f[0]**2+f[6]**2==21*c*c/4
    assert 3*f[3]**2+f[7]**2==c**4/12 and f[9]**2==c*c/4
    print('cubic family: 8v Hperp = -k^3 c^5/2 and velocity slot identities')

def full():
    hmax=Q(44,7*128)
    assert hmax<(Q(16,25)-Q(3,8))**2
    assert Q(2,5)*hmax<Q(1,10)
    coeff=Q(5,7)-Q(5,3)*(Q(1,2)+Q(1,6)+Q(1,2))*Q(1,100)
    assert coeff==Q(1751,2520)>0
    print('link estimate: rational bounds on h, epsilon and coefficient 1751/2520')

def identities(data):
    field=diag()
    reduced()
    signed_algebra(data)
    cubic(field)
    full()

if __name__=='__main__':
    P,data,hi,borders=derive()
    identities(data)

