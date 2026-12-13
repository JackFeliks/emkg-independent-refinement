"""Directed fixed-point enclosures. Integer arithmetic, no elementary function library."""
from fractions import Fraction as Q
from math import isqrt
S=1<<224

def ceildiv(n,d):
    return -((-n)//d)

class I:
    __slots__=('l','u')
    def __init__(self,l,u):
        if l>u: raise ArithmeticError('empty interval')
        self.l=l
        self.u=u
    def __add__(a,b):
        if isinstance(b,AD):return NotImplemented
        b=pt(b)
        return I(a.l+b.l,a.u+b.u)
    __radd__=__add__
    def __neg__(a):return I(-a.u,-a.l)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if isinstance(b,AD):return NotImplemented
        b=pt(b)
        z=(a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u)
        return I(min(z)//S,ceildiv(max(z),S))
    __rmul__=__mul__
    def reciprocal(a):
        if a.l<=0<=a.u: raise ArithmeticError('division by zero possible')
        return I(S*S//a.u,ceildiv(S*S,a.l))
    def __truediv__(a,b):return a*pt(b).reciprocal()
    def __rtruediv__(a,b):return b*a.reciprocal()
    def __pow__(a,n):
        if n==0:return pt(1)
        if n==1:return a
        if n==2:return I(0 if a.l<=0<=a.u else min(a.l*a.l,a.u*a.u)//S,
                          ceildiv(max(a.l*a.l,a.u*a.u),S))
        if n==3:return a**2*a
        raise ValueError(n)
    def sqrt(a):
        if a.l<0: raise ArithmeticError('negative sqrt possible')
        return I(isqrt(a.l*S),isqrt(a.u*S)+1)
    def mag(a):return max(-a.l,a.u)
    def __lt__(a,b):return a.l<pt(b).l
    def __le__(a,b):return a.l<=pt(b).u

def pt(x):
    if isinstance(x,I):return x
    if isinstance(x,int):return I(x*S,x*S)
    z=Q(x)*S
    return I(z.numerator//z.denominator,ceildiv(z.numerator,z.denominator))

def box(x,r):
    a=pt(x)
    return I(a.l-r,a.u+r)

class AD:
    __slots__=('v','g')
    def __init__(self,v,g):
        self.v=pt(v)
        self.g=g
    def __add__(a,b):
        if not isinstance(b,AD):return AD(a.v+b,a.g)
        return AD(a.v+b.v,[i+j for i,j in zip(a.g,b.g)])
    __radd__=__add__
    def __neg__(a):return AD(-a.v,[-i for i in a.g])
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,AD):return AD(a.v*b,[i*b for i in a.g])
        return AD(a.v*b.v,[i*b.v+j*a.v for i,j in zip(a.g,b.g)])
    __rmul__=__mul__
    def reciprocal(a):
        r=a.v.reciprocal()
        return AD(r,[-(r**2)*i for i in a.g])
    def __truediv__(a,b):return a*(b.reciprocal() if isinstance(b,AD) else pt(b).reciprocal())
    def __rtruediv__(a,b):return b*a.reciprocal()
    def __pow__(a,n):return AD(a.v**n,[n*(a.v**(n-1))*i for i in a.g])
    def sqrt(a):
        r=a.v.sqrt()
        return AD(r,[i/(2*r) for i in a.g])
    def __lt__(a,b):return a.v<(b.v if isinstance(b,AD) else b)
    def __le__(a,b):return a.v<=(b.v if isinstance(b,AD) else b)
