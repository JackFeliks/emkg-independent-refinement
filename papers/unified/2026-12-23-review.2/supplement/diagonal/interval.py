"""Rational Taylor enclosures for the isotropic fixed input. Standard library only."""
from fractions import Fraction as Q
from math import prod

def require(test, name):
    if not test:
        raise ValueError(name)

class I:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
        require(self.lo <= self.hi, 'empty interval')

    def __add__(self, b):
        b = interval(b)
        return I(self.lo+b.lo, self.hi+b.hi)
    __radd__ = __add__

    def __mul__(self, b):
        b = interval(b)
        p = [a*t for a in (self.lo,self.hi) for t in (b.lo,b.hi)]
        return I(min(p),max(p))
    __rmul__ = __mul__

    def mag(self):
        return max(abs(self.lo),abs(self.hi))

    def power(self, r):
        # q > 0. Between 1 and q, sqrt(q) lies in the same interval.
        r = Q(r)
        require(self.lo > 0 and r.denominator in (1,2), 'power domain')
        n = r.numerator // r.denominator
        p = (self.lo**n, self.hi**n)
        y = I(min(p),max(p))
        if r.denominator == 2:
            y = y * I(min(1,self.lo),max(1,self.hi))
        return y

def interval(a):
    return a if isinstance(a,I) else I(a)

# (coefficient, powers of q, pi, alpha, s, phi, p) in the restricted Hamiltonian
H = [(Q(-9,2),(Q(1,2),2,1,0,0,0)), (Q(-9,2),(Q(-1,2),1,2,1,0,0)),
     (Q(3,8),(Q(-3,2),0,3,2,0,0)), (Q(1,2),(Q(-3,2),0,1,0,0,2)),
     (Q(1,8),(Q(3,2),0,1,0,2,0))]
x = tuple(map(Q,(1,Q(-1,3),1,0,2,0)))

def derivative(terms,i,factor=1):
    return [(v*p[i]*factor,p[:i]+(p[i]-1,)+p[i+1:]) for v,p in terms if p[i]]

F = [derivative(H,i^1,(1 if i%2==0 else -1)*Q(1,3 if i<2 else 1))
     for i in range(6)]
full = derivative(H,2)
D = [(v,p) for v,p in full if p[3]==0]

# An accepted midpoint belongs to x + [-2/5,2/5]^6.
# Bound the absolute row sums of f' on this convex region term by term.
def uniqueness(K):
    r = Q(2,5)
    def bound(terms):
        return sum(abs(v)*I(1-r,1+r).power(p[0]).mag()*
                   prod((abs(a)+r)**n for a,n in zip(x[1:],p[1:]))
                   for v,p in terms)
    factor = K/2*max(sum(bound(derivative(row,i)) for i in range(6)) for row in F)
    require(factor <= Q(931,2400) < 1, 'accepted uniqueness')
    print('upper Lipschitz bound',factor)

# A jet of order d has rational entries below d. Its final entry encloses
# the coefficient of k^d in the remainder for every 0 <= k <= K.
def add(a,b):
    require(len(a)==len(b),'jet length')
    return [s+t for s,t in zip(a,b)]

def scale(v,a):
    return [v*t for t in a]

def mul(a,b,K):
    d=len(a)-1
    require(len(b)==d+1,'product order')
    result=[Q(0)]*(d+1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            if i+j<=d:
                result[i+j] += v*w
            else:
                result[d] += v*w*I(0,K**(i+j-d))
    return result

def total(a,K):
    v=interval(a[-1])
    for c in reversed(a[:-1]):
        v = I(0,K)*v+c
    return v

def power(q,r,K):
    d=len(q)-1
    require(d>=1 and q[0]==1,'expansion at one')
    one=[Q(1)]+[Q(0)]*d
    u=[Q(0)]+q[1:]
    result=one
    term=one
    for j in range(1,d+1):
        term=scale((r-j+1)/Q(j),mul(term,u,K))
        if j==d:
            # Lagrange remainder. The convex hull of q and 1 is enclosed
            # since the interval evaluation includes k=0.
            require(all(t==0 for t in term[:d]),'remainder order')
            term[d]=term[d]*total(q,K).power(r-d)
        result=add(result,term)
    return result

def evaluate(terms,point,K):
    out=[Q(0)]*len(point[0])
    for v,p in terms:
        a=scale(v,power(point[0],p[0],K))
        for b,n in zip(point[1:],p[1:]):
            for _ in range(n):
                a=mul(a,b,K)
        out=add(out,a)
    return out

def image(m,K):
    # Multiplication by k shifts the tail above order d.
    return [[a]+scale(Q(1,2),v[:-2]+[v[-2]+I(0,K)*v[-1]])
            for a,v in zip(x,[evaluate(row,m,K) for row in F])]

def enclose(K=Q(1,100)):
    uniqueness(K)
    d=6
    m=[[a]+[Q(0)]*d for a in x]
    for _ in range(d-1):
        m=[a[:-1]+[Q(0)] for a in image(m,K)]
    radius=250
    for a in m:
        a[-1]=I(-radius,radius)
        require(K*total(a[1:],K).mag()<Q(2,5),'trial cube')
    narrowed=image(m,K)
    for a,b in zip(m,narrowed):
        require(a[:-1]==b[:-1] and b[-1].mag()<radius,'self-map')
    # Every fixed point is also in the image. Use that sharper box.
    m=narrowed
    # The midpoint box is inside the large uniqueness cube. Its endpoints
    # are in the chart. Each four-entry increment is at most 4*k.
    require(all(total(t[1:],K).mag()<=1 for t in m) and 16*K<1 and 2*K<1,
            'increment or chart')
    y=[[a]+scale(2,t[1:]) for a,t in zip(x,m)]
    require(y[2][1]==Q(3,2) and y[3][4]==Q(-1,16) and
            evaluate(D,y,K)[4]==Q(-9,64) and evaluate(full,y,K)[4]==Q(-21,64),
            'fourth-order check')
    for label,v,n,c in [('projected endpoint',evaluate(D,y,K),3,Q(-1,16)),
                        ('full endpoint',evaluate(full,y,K),3,Q(-1,16)),
                        ('midpoint',evaluate(D,m,K),3,Q(1,16)),
                        ('primary endpoint',y[3],4,Q(-1,16))]:
        require(v[:n]==[0]*n and v[n]==c,'leading term')
        z=total(v[n:],K)
        z=z*(1 if c>0 else -1)
        require(Q(3,50)<z.lo and z.hi<Q(7,100),'strict signs '+label)
        print(label,'signed magnitude / k^%d in (3/50,7/100)'%n)
    print('uniform step range 0 < k <=',K)

if __name__=='__main__':
    enclose()
