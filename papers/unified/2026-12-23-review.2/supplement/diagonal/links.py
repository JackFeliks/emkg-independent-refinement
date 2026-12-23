"""Integer interval check of the large-metric exclusion for the homogeneous step.

Run with Python 3.10 or later. Each bisection covers a continuum of
parameters. Only the enclosing interval endpoints are on a dyadic mesh.
"""
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

BITS = 23
U = 1 << BITS


class Interval:
    """Closed interval [lo/U, hi/U]. Integer arguments of operations are exact."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(self, y):
        if isinstance(y, int):
            return Interval(self.lo + U*y, self.hi + U*y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        if isinstance(y, int):
            return self + (-y)
        return Interval(self.lo - y.hi, self.hi - y.lo)

    def __rsub__(self, n):
        return Interval(n*U - self.hi, n*U - self.lo)

    def __mul__(self, y):
        if isinstance(y, int):
            assert y >= 0
            return Interval(self.lo*y, self.hi*y)
        p = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
        return Interval(min(p)//U, -(-max(p)//U))

    __rmul__ = __mul__

    def sq(self):
        a,b = self.lo**2, self.hi**2
        lo = 0 if self.lo <= 0 <= self.hi else min(a,b)//U
        return Interval(lo, -(-max(a,b)//U))

    def __truediv__(self, y):
        if isinstance(y, int):
            assert y > 0
            return Interval(self.lo//y, -(-self.hi//y))
        assert y.lo > 0
        low = self.lo*U // (y.hi if self.lo >= 0 else y.lo)
        high = -((-self.hi*U) // (y.lo if self.hi >= 0 else y.hi))
        return Interval(low, high)


def exclude(box, large=True):
    a,f,t,d,c,R = box
    y2 = a*f
    y1 = y2*t
    if large:
        y1.hi = min(y1.hi, -(-U//50))
        if y1.lo > y1.hi:
            return 'metric'
    b = (1-y1, 1-y2, 1-a)
    S = sum(b)
    T = sum(x.sq() for x in b)
    eta = d - S/2
    H = (S.sq() - 2*T + 4*S + 8*d*(S-1) - 12*d.sq())/24
    if c.lo > H.hi:
        return 'lapse'
    c = Interval(c.lo, min(c.hi,H.hi))
    E = 2*(H-c)
    E.lo = max(E.lo,0)
    r = c*(2-c)
    r.hi = min(r.hi,U)
    if R.lo > 4*r.hi:
        return 'mass'
    R = Interval(R.lo, min(R.hi,4*r.hi))
    if (256*R*(1-d).sq() - 9*(2-c).sq()).lo > 0:
        return 'step'
    L0 = S + d*(2+S/2) + (S.sq()-2*T)/4 - 6*c*(1-c)
    P = (L0-3*R/4)/(2*(1+t+t*f))
    if P.hi < 0:
        return 'trace'
    P.lo = max(0,P.lo)
    residual = t*(P*(2-c)).sq() - a*R
    if not residual.lo <= 0 <= residual.hi:
        return 'determinant'
    g = []
    for x,p in zip(b,(P,t*P,t*f*P),strict=True):
        z = 2*p + (1+x)*(x-S) + eta*(d-x) + 3*r
        if z.hi < -3*E.hi:
            return 'stress'
        z.lo = max(z.lo,-3*E.hi)
        g.append(z)
    if sum(z.hi < 0 for z in g) >= 2:
        return 'rank'
    cap = 3*E*(R-1)
    upper = max(cap.hi,(cap*t*f).hi)
    if (R*(t*f*g[0]+f*g[1]+g[2])).hi < -upper:
        return 'link'
    if (g[0]+t*g[1]+t*f*g[2]).lo > upper:
        return 'chord'
    return ''


def main():
    # The limiting identity at k = 0 obeys the necessary conditions
    # without the large-metric restriction. The restriction must reject it.
    one, zero = Interval(U,U), Interval(0,0)
    identity = one, one, one, zero, zero, zero
    assert not exclude(identity, False) and exclude(identity) == 'metric'
    # A nonzero box must also survive the algebraic filters alone.
    # This tests the procedure and makes no root-existence assertion.
    bounds = ((27,28),(99,100),(99,100),(99,100),(31,33),(210,220))
    probe = tuple(Interval(i*U//100, -(-j*U//100)) for i,j in bounds)
    assert not exclude(probe, False) and exclude(probe) == 'metric'
    initial = (Interval(0,2*U), Interval(0,U), Interval(0,U),
               Interval(-U,U), Interval(0,7*U//8), Interval(0,4*U))
    stack = [(initial,0)]
    depth = branches = 0
    count = Counter()
    while stack:
        box, level = stack.pop()
        depth = max(level,depth)
        reason = exclude(box)
        if reason:
            count[reason] += 1
            continue
        widths = [(x.hi-x.lo)*s for x,s in zip(box,(1,1,1,2,2,1),strict=True)]
        j = widths.index(max(widths))
        x = box[j]
        mid = (x.lo+x.hi)//2
        if not x.lo < mid < x.hi or level >= 96:
            raise RuntimeError(('unresolved',[(w.lo,w.hi) for w in box]))
        branches += 1
        for half in (Interval(x.lo,mid),Interval(mid,x.hi)):
            stack.append((box[:j]+(half,)+box[j+1:],level+1))
    leaves = sum(count.values())
    assert branches+1 == leaves and len(count) == 10
    print('Exclusions', sorted(count.items()))
    print('Leaves',leaves,'maximum depth',depth)


if __name__ == '__main__':
    main()

