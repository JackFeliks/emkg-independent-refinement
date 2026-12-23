"""Independent exact arithmetic for signed elimination. Python 3.12 standard library only."""
import itertools
from fractions import Fraction as Q
from math import gcd, comb

def sg(v):
    return int(v > 0) - int(v < 0)

def trimmed(p):
    while p and not p[-1]:
        p.pop()
    return p

def primitive(f):
    content=gcd(*f)
    return [v//content for v in f] if content else []

def derivative(p):
    return [i*p[i] for i in range(1,len(p))]

def peval(f,x):
    """Integer numerator of f(x), scaled by denominator(x)**deg(f)."""
    t=0
    d=1
    for v in reversed(f):
        t=t*x.numerator+d*v
        d*=x.denominator
    return t

def prem(f,g):
    """Return (lc(g)**e * rem(f,g), e). No division in this loop."""
    r=list(f)
    lead=g[-1]
    e=0
    while len(r)>=len(g):
        a=r[-1]
        delta=len(r)-len(g)
        r=[lead*x for x in r]
        for j,c in enumerate(g):
            r[j+delta]-=a*c
        trimmed(r)
        e+=1
    return r,e

def resultant(f,g):
    """Integer resultant. Primitive remainder recursion with explicit factors."""
    if not f or not g: return 0
    m,n=len(f)-1,len(g)-1
    if n==0: return g[0]**m
    sign=(-1)**(m*n)
    if n>m: return sign*resultant(g,f)
    r,e=prem(f,g)
    if not r: return 0
    scale=gcd(*r)
    val=sign*scale**n*resultant(g,[x//scale for x in r])
    power=m+1-len(r)-n*e
    if power>=0: return val*g[-1]**power
    quotient,rem=divmod(val,g[-1]**(-power))
    assert not rem
    return quotient

def interpolate(xs,ys):
    """Exact Newton interpolation on integers with integral monomial coefficients."""
    work=list(ys)
    out=[0]*len(ys)
    basis=[1]
    for j in range(len(xs)):
        for i,c in enumerate(basis):
            out[i]+=work[0]*c
        basis=[a-xs[j]*b for a,b in zip([0]+basis,basis+[0])]
        nxt=[]
        for i in range(len(work)-1):
            q,r=divmod(work[i+1]-work[i],xs[i+j+1]-xs[i])
            assert not r
            nxt.append(q)
        work=nxt
    return trimmed(out)

class Sturm:
    def __init__(self,f):
        assert len(f)>1
        self.chain=[primitive(f),primitive(derivative(f))]
        while True:
            g=self.chain[-1]
            r,e=prem(self.chain[-2],g)
            if not r: break
            factor=-(sg(g[-1])**e)
            self.chain.append([factor*c for c in primitive(r)])
        self.gcd_degree=len(self.chain[-1])-1

    def v(self,x):
        if x=='-inf':
            signs=[sg(p[-1])*(-1)**(len(p)-1) for p in self.chain]
        elif x=='+inf':
            signs=[sg(p[-1]) for p in self.chain]
        else:
            signs=[sg(peval(p,x)) for p in self.chain]
            assert signs[0]!=0, ('endpoint zero',str(x))
        signs=[s for s in signs if s]
        return sum(a!=b for a,b in zip(signs,signs[1:]))

    def count(self,l,r):
        return self.v(l)-self.v(r)

    def isolate(self,l,r):
        n=self.count(l,r)
        if n==0: return []
        if n==1: return [(l,r)]
        mid=Q(l+r,2)
        return self.isolate(l,mid)+self.isolate(mid,r)

def narrow(f,ab,iterations=100):
    l,r=ab
    s=sg(peval(f,l))
    assert s and sg(peval(f,r))==-s
    for _ in range(iterations):
        m=Q(l+r,2)
        t=sg(peval(f,m))
        assert t
        if s==t: l=m
        else: r=m
    return (l,r)

class Box:
    """Closed intervals with rational endpoints and exact operations."""
    def __init__(self,x,y=None):
        self.lo=Q(x)
        self.hi=Q(x if y is None else y)
        assert self.lo<=self.hi
    def __repr__(self):
        return str((str(self.lo),str(self.hi)))
    def sign(self):
        if self.lo>0: return 1
        if self.hi<0: return -1
        if self.lo==self.hi==0: return 0
        raise ArithmeticError('uncertain sign')
    def has(self,v):
        return self.lo<=v<=self.hi
    def __neg__(self):
        return Box(-self.hi,-self.lo)
    def __add__(self,other):
        other=box(other)
        return Box(self.lo+other.lo,self.hi+other.hi)
    __radd__=__add__
    def __sub__(self,other): return self+(-other)
    def __rsub__(self,other): return (-self)+other
    def __mul__(self,other):
        other=box(other)
        corners=[a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return Box(min(corners),max(corners))
    __rmul__=__mul__
    def recip(self):
        assert not self.has(0)
        return Box(1/self.hi,1/self.lo)
    def __truediv__(self,other): return self*box(other).recip()
    def __rtruediv__(self,other): return self.recip()*other
    def __pow__(self,n):
        if n<0: return self.recip()**(-n)
        if n==0: return Box(1)
        if n%2==1: return Box(self.lo**n,self.hi**n)
        return Box(0 if self.has(0) else min(self.lo**n,self.hi**n),
                   max(self.lo**n,self.hi**n))

def box(x): return x if isinstance(x,Box) else Box(x)

class Bi:
    """Sparse integer polynomials in k,z. Ascending coefficient arrays elsewhere."""
    def __init__(self,a):
        self.c={ij:v for ij,v in a.items() if v}
    def __eq__(self,other): return self.c==bi(other).c
    def __neg__(self): return Bi({ij:-v for ij,v in self.c.items()})
    def __add__(self,other):
        c=self.c.copy()
        for ij,v in bi(other).c.items():
            c[ij]=c.get(ij,0)+v
        return Bi(c)
    __radd__=__add__
    def __sub__(self,other): return self+(-other)
    def __rsub__(self,other): return other+(-self)
    def __mul__(self,other):
        c={}
        other=bi(other)
        for (i,j),v in self.c.items():
            for (p,q),u in other.c.items():
                pair=(i+p,j+q)
                c[pair]=c.get(pair,0)+v*u
        return Bi(c)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        result=bi(1)
        for _ in range(n):
            result=result*self
        return result
    def degree(self):
        return tuple(max(ij[h] for ij in self.c) for h in (0,1))
    def primitive(self):
        g=gcd(*self.c.values())
        return Bi({ij:v//g for ij,v in self.c.items()})
    def z_array(self,x):
        """Specialize k to x. Return coefficients multiplied by denominator(x)^deg_k."""
        m,n=self.degree()
        row=[0]*(n+1)
        for (i,j),c in self.c.items():
            row[j]+=c*x.numerator**i*x.denominator**(m-i)
        return trimmed(row)
    def k_array(self):
        m,n=self.degree()
        assert n==0
        return [self.c.get((i,0),0) for i in range(m+1)]
    def at(self,x,y):
        return sum(c*x**i*y**j for (i,j),c in self.c.items())
    def diff(self,axis):
        return Bi({(i-(axis==0),j-(axis==1)):c*(i,j)[axis]
                   for (i,j),c in self.c.items() if (i,j)[axis]})
    def deflate(self):
        """Remove integer content and every factor z, z^2+4; record both powers."""
        a=min(j for i,j in self.c)
        f=Bi({(i,j-a):c for (i,j),c in self.c.items()})
        e=0
        while True:
            tmp=f.c.copy()
            out={}
            for n in range(f.degree()[1],1,-1):
                for i in range(f.degree()[0]+1):
                    v=tmp.pop((i,n),0)
                    if v:
                        out[i,n-2]=v
                        tmp[i,n-2]=tmp.get((i,n-2),0)-4*v
            if any(tmp.values()): break
            e+=1
            f=Bi(out)
        return f.primitive(),a,e

def bi(x): return x if isinstance(x,Bi) else Bi({(0,0):x})
K=Bi({(1,0):1})
Z=Bi({(0,1):1})

def sylvester_resultant(f,g):
    """Direct sparse expansion of the signed Sylvester determinant in k,z."""
    m,n=len(f)-1,len(g)-1
    rows=[]
    for p,r in ((f,n),(g,m)):
        for i in range(r):
            rows.append([0]*i+p[::-1]+[0]*(r-1-i))
    result=bi(0)
    for perm in itertools.permutations(range(m+n)):
        if any(rows[i][col]==0 for i,col in enumerate(perm)): continue
        inversions=sum(c>d for a,c in enumerate(perm) for d in perm[a+1:])
        prod=bi((-1)**inversions)
        for i,col in enumerate(perm):
            prod=prod*rows[i][col]
        result+=prod
    return result

def parity(f):
    values={(i+j)%2 for i,j in f.c}
    assert len(values)==1
    return next(iter(values))

def elim_z(f,g):
    """Interpolate Res_z. Symmetry under (-k,-z) permits a basis in k**2."""
    u,m=f.degree()
    v,n=g.degree()
    bound=m*v+n*u
    p=(parity(f)*n+parity(g)*m+m*n)%2
    xs=range(1,(bound-p)//2+2)
    def value(x):
        a,b=f.z_array(x),g.z_array(x)
        assert len(a)==m+1 and len(b)==n+1
        return resultant(a,b)
    ys=[]
    for x in xs:
        q,r=divmod(value(x),x**p)
        assert not r
        ys.append(q)
    cs=interpolate([x*x for x in xs],ys)
    out=[0]*(p+2*len(cs)-1)
    out[p::2]=cs
    for x in (-7,len(xs)+3):
        assert peval(out,x)==value(x)
    return primitive(out)

