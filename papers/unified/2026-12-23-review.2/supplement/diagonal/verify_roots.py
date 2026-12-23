"""Exact certificate for the homogeneous diagonal midpoint theorem.
Python >= 3.10, SymPy >= 1.12. Run python verify_roots.py.
Optional --direct also computes the full symbolic discriminant.
No floating-point arithmetic enters the tests or the output.
"""
from fractions import Fraction as Q
from math import comb, factorial
from sys import argv
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O: assertions are part of the proof")

b,z,k=sp.symbols('b z k')
t=1+z**2/4
d=1-k/(2*z)
A=b**2/4+(2*d+1)*b-d**2-2*d/3-z**2/t
V=d**2/2+2*d/3-3*d*b/4+z**2*(z**2/4-sp.Rational(1,2))/t**2
B=V**2-z**2*(1-b)
C=sp.rem(B,A,b)
H=sp.cancel(C.coeff(b,1))
I=sp.cancel(C.subs(b,0))
assert sp.cancel(C-H*b-I)==0

def num(f):
    return sp.cancel(f).as_numer_denom()[0]

P=sp.Poly(num(I**2/4-(2*d+1)*I*H-(d**2+2*d/3+z**2/t)*H**2),k,z,domain='ZZ')
assert P.degree(z)==28 and P.degree(k)==8
assert sp.Poly(P.as_expr(),z).LC().is_Integer
assert sp.Poly(P.as_expr().subs(z,0),k).monoms()==[(8,)]

def discriminant():
    # The discriminant of a degree-n polynomial has coefficient degree
    # 2n-2, so the k degree here is at most 54*8. Interpolate at integers.
    n=2*(P.degree(z)-1)*P.degree(k)
    vals=[int(P.eval(k,i).discriminant()) for i in range(1,n+2)]
    coeff=[]
    for j in range(n+1):
        a,r=divmod(vals[0],factorial(j))
        assert not r
        coeff.append(a)
        vals=[v-u for u,v in zip(vals,vals[1:])]
    p=sp.Poly(0,k,domain='ZZ')
    for j in range(n,-1,-1):
        p=p*sp.Poly(k-j-1,k)+coeff[j]
    if '--direct' in argv:
        assert p==sp.Poly(sp.discriminant(P.as_expr(),z),k,domain='ZZ')
    return p.as_expr()

def coeffs(p,x):
    return list(map(int,sp.Poly(p,x,domain="QQ").clear_denoms()[1].all_coeffs()[::-1]))

def shift(c,l):
    # q^n f((p+X)/q), for l=p/q and f with ascending coefficients c
    n=len(c)-1
    p,q=l.numerator,l.denominator
    return [sum(c[i]*comb(i,j)*p**(i-j)*q**(n-i) for i in range(j,n+1))
            for j in range(n+1)]

def variation(c):
    signs=[v>0 for v in c if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def interval_count(c,l,r):
    # Sign variations after (1+X)^n f((l+rX)/(1+X)), up to a positive factor.
    n=len(c)-1
    p,q=l.numerator,l.denominator
    u,v=r.numerator,r.denominator
    a=shift(c,l)
    e=[sum(a[i]*comb(n-i,j-i)*(u*q-p*v)**i*v**(n-i) for i in range(j+1))
       for j in range(n+1)]
    assert r>l and e[0] and e[-1]
    return variation(e)

def check_poly(name,f,order,degree,expected=0,right=Q(3,8)):
    c=coeffs(f,k)
    assert c[order] and not any(c[:order]) and len(c)==degree+order+1
    c=c[order:]
    v=interval_count(c,0,right)
    assert v==expected
    print(name,order,degree,v,sep=' | ')
    return c

P0=P.as_expr()
print('polynomial | order at zero | residual degree | variations')
gc=check_poly('H,I',sp.resultant(num(H),num(I),z),16,28)
for sign,degree in [(1,16),(-1,20)]:
    check_poly('b='+str(sign),sp.resultant(num(A.subs(b,sign)),num(B.subs(b,sign)),z),8,degree)
for name,c,m,n in [('k/4',k/4,8,20),('k/2',k/2,12,16),('1',1,0,8)]:
    check_poly('z='+name,P0.subs(z,c),m,n)
check_poly('z=1/2 (up to 1/100)',P0.subs(z,sp.Rational(1,2)),0,8,right=Q(1,100))
dc=check_poly('discriminant',discriminant(),72,144,2)
for l,r in [(Q(10822,100000),Q(10823,100000)),(Q(344261,1000000),Q(344263,1000000))]:
    assert interval_count(dc,l,r)==1
    print('one simple discriminant zero in',l,r)

# The discriminant after removing the zero at the origin still has
# a repeated factor. Check its support and both in-range zeros.
g_red=sp.Poly.from_list(gc[::-1],k,domain='QQ')
d_red=sp.Poly.from_list(dc[::-1],k,domain='QQ')
rest=d_red.exquo(g_red**2)
assert rest.degree()==88 and g_red.degree()==28
assert g_red.gcd(g_red.diff()).degree()==rest.gcd(rest.diff()).degree()==0
assert g_red.gcd(rest).degree()==0
for floor in (108226855984818,344262082941731):
    assert interval_count(dc,Q(floor,10**15),Q(floor+1,10**15))==1

class Box:
    def __init__(self,l,r=None):
        self.l=Q(l)
        self.r=Q(l if r is None else r)
        assert self.l<=self.r
    @staticmethod
    def box(x):
        return x if isinstance(x,Box) else Box(x)
    def __neg__(self):
        return Box(-self.r,-self.l)
    def __add__(self,x):
        x=self.box(x)
        return Box(self.l+x.l,self.r+x.r)
    __radd__=__add__
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return -self+x
    def __mul__(self,x):
        x=self.box(x)
        v=[a*b for a in (self.l,self.r) for b in (x.l,x.r)]
        return Box(min(v),max(v))
    __rmul__=__mul__
    def inv(self):
        assert self.l*self.r>0
        return Box(1/self.r,1/self.l)
    def __truediv__(self,x):
        return self*self.box(x).inv()
    def __rtruediv__(self,x):
        return self.inv()*x
    def __pow__(self,n):
        assert n in (2,3)
        if n==3:
            return Box(self.l**3,self.r**3)
        a,b=self.l**2,self.r**2
        return Box(0 if self.l<=0<=self.r else min(a,b),max(a,b))
    def inside(self,l,r):
        return l<self.l and self.r<r

def horner(c,x):
    a=0
    for v in reversed(c):
        a=a*x+v
    return a

def isolate(c):
    # Cover all positive roots. Descartes variation 1 gives exactly one
    # root; deeper bisection then uses only integer sign comparisons.
    a=shift(c,4)
    assert a[0] and variation(a)==0
    def sub(l,r):
        v=interval_count(c,l,r)
        if not v:
            return []
        if v>1:
            m=(l+r)/2
            return sub(l,m)+sub(m,r)
        left=horner(c,l)
        assert left*horner(c,r)<0
        for _ in range(100):
            m=(l+r)/2
            mid=horner(c,m)
            assert mid
            if left*mid>0:
                l=m
            else:
                r=m
        return [Box(l,r)]
    return sub(Q(0),Q(4))

def floor_bound(x):
    return x.numerator//x.denominator

def bracket(x,digits,squared=False):
    from math import isqrt
    unit=10**digits
    if squared:
        v=isqrt(floor_bound(x.l*unit**2))
        assert x.inside(Q(v,unit)**2,Q(v+1,unit)**2)
    else:
        v=floor_bound(x.l*unit)
        assert x.inside(Q(v,unit),Q(v+1,unit))
    return v

def tests(ki,L,counts,lapses,accepted):
    print('\nk =',ki,'L =',L)
    ki_sp=sp.Rational(ki.numerator,ki.denominator)
    c=coeffs(P.eval(k,ki_sp).as_expr(),z)
    neg=isolate([a*(-1)**i for i,a in enumerate(c)])
    pos=isolate(c)
    ri=sp.cancel((-I/H).subs(k,ki_sp)).as_numer_denom()
    den=sp.lcm([sp.denom(a) for p in ri for a in sp.Poly(p,z).all_coeffs()])
    cn,cd=[coeffs(p*den,z) for p in ri]
    # The same positive common multiplier clears both denominators.
    assert sp.cancel(sum(a*z**i for i,a in enumerate(cn))/sum(a*z**i for i,a in enumerate(cd))+I.subs(k,ki_sp)/H.subs(k,ki_sp))==0
    kinds=[]
    found=[]
    passes=[]
    for Z in pos:
        if Z.r<ki/4:
            kinds.append('L')
            continue
        assert Z.l>ki/4
        b0=horner(cn,Z)/horner(cd,Z)
        if b0.r < -1:
            kinds.append('M')
            continue
        assert b0.inside(-1,1)
        D=1-ki/(2*Z)
        T=1+Z**2/4
        V0=D**2/2+2*D/3-3*D*b0/4+Z**2*(Z**2/4-Q(1,2))/T**2
        if V0.r<0:
            kinds.append('S')
            continue
        assert V0.l>0
        if Z.r<ki/2: kinds.append('a')
        elif Z.inside(ki/2,1):
            if ki==Q(1,100):
                assert Z.r<Q(1,2) if 'b' not in kinds else Z.l>Q(1,2)
            kinds.append('b')
        else:
            assert Z.l>1
            kinds.append('c')
        # At a valid zero, sqrt(1-b)=V/z. All values are midpoint data.
        q=1/(1-b0)
        alpha=2*Z/ki
        vol=(Z/V0)**3
        pi=-vol*(D+b0/2)/(6*Z*q)
        sigma=vol*(D-3*b0/2)/(3*Z*alpha)
        phi=2/T
        p=-vol*Z/(2*T)
        slots=[4*(3*(q-1)**2+(alpha-1)**2),4*(3*(pi+Q(1,3))**2+sigma**2),
               4*(phi-2)**2,4*p**2]
        jump=Box(max(x.l for x in slots),max(x.r for x in slots))
        # Elementary Archimedean bounds 3 < pi < 22/7
        below=jump.r<=ki or (jump.r-ki)**2 < Q(6,L)
        above=jump.l>ki and (jump.l-ki)**2 > Q(44,7*L)
        assert below != above
        passes.append(below)
        lapse=bracket(2*alpha-1,6)
        found.append(lapse)
        print('  floor(10^6 * endpoint lapse), floor(10^6 * jump), pass =',
              lapse,bracket(jump,6,True),below)
    print('negative, positive, classifications =',len(neg),len(pos),''.join(kinds))
    assert (len(neg),''.join(kinds))==counts
    assert found==lapses and passes==accepted

tests(Q(1,100),128,(3,'LLaSSMMbbcM'),[248897,1015229,342229643,523079803],[False,True,False,False])
tests(Q(1,10),8192,(3,'LLaSSMMbbcM'),[248242,1177770,29203106,53750643],[False,True,False,False])
tests(Q(3,20),8192,(1,'LLaSSMMbbcM'),[248069,1296220,17672768,36187166],[False]*4)
tests(Q(3,8),128,(1,'LLaSSMMcM'),[248885,14790151],[False,False])
print('\nAll exact checks passed.')
