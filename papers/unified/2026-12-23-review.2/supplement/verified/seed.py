"""Initial projected magnetic data, with elementary integer enclosures."""
from fractions import Fraction as Q
from math import factorial
from dataset import L, W, check


def machin(n):
    def series(d, count):
        return sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(count))
    # n is even. Each arctangent series alternates with decreasing terms.
    check(n % 2 == 0, 'Machin parity')
    return (16*series(5,n) - 4*series(239,n-1),
            16*series(5,n-1) - 4*series(239,n))


def bounds():
    lower, upper = machin(64)
    check(3 < lower < upper < 4, 'pi')
    check(Q(float.fromhex('0x1.921fb54442d18p+2')) < 2*lower <
          2*upper < Q(float.fromhex('0x1.921fb54442d19p+2')), '2 pi enclosure')
    check(Q(4**33, factorial(33)) < Q(1e-17), 'degree-32 remainder')
    return 2*lower/L, 2*upper/L


def floor(q):
    return q.numerator // q.denominator


def mul(x,y):
    a,b = x
    c,d = y
    products = (a*c, a*d, b*c, b*d)
    return min(products)//W, -((-max(products))//W)


def trig(x, odd):
    # Taylor polynomial through order 72. The coefficient of x^72 in sin is zero.
    check(0 <= x[0] <= x[1] <= 7*W, 'seed angle')
    z = mul(x,x)
    v = W,W
    for j in range(72-odd, 1, -2):
        a,b = mul(z,v)
        d = j*(j-1)
        v = W+((-b)//d), W-(a//d)
    if odd:
        v = mul(x,v)
    return v[0]-REMAINDER, v[1]+REMAINDER


REMAINDER = -((-W*7**73)//factorial(73))


def verify_seed(x, widths):
    # All intervals use the common denominator W. Evaluate p2 by the
    # periodic trigonometric identity -cos(ih) sin(h/2) / h.
    hlo,hhi = bounds()
    hl,hu = floor(W*hlo), -floor(-W*hhi)
    st = trig((hl//2, (hu+1)//2), 1)
    ratio = (st[0]*W//hu, -((-st[1]*W)//hl))
    zero,one = (0,0),(W,W)
    def plus_one(t):
        return W+t[0], W+t[1]
    worst = Q(0)
    for i,centre in enumerate(x):
        theta = i*hl, i*hu
        B = plus_one(trig(theta, 1))
        C = trig(theta,0)
        E = plus_one(trig(((2*i+1)*hl//2, ((2*i+1)*hu+1)//2),1))
        B2,C2 = mul(B,B),mul(C,C)
        xy = (-B2[1])//2, -(B2[0]//2)
        xy2 = mul(xy,xy)
        # 1/4 + rho/2 + xy^2 = (12 + 20 B^2 + 5 C^2)/16 + xy^2
        yy = ((12*W + 20*B2[0] + 5*C2[0])//16 + xy2[0],
              (12*W + 20*B2[1] + 5*C2[1]+15)//16 + xy2[1])
        p = mul(C,ratio)
        target = (one, one, one, zero, one, zero, zero, zero, B, one, zero,
                  one, yy, yy, xy, zero, zero, zero, E, zero, one, (-p[1],-p[0]))
        for j,((a,b),m,r) in enumerate(zip(target,centre,widths,strict=True)):
            check(m-r <= a <= b <= m+r, f'seed box at site {i}, field {j}')
            extent = max(m-a,b-m)
            if extent*worst.denominator > r*worst.numerator:
                worst = Q(extent,r)
    return worst
