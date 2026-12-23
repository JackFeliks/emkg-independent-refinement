"""Bounds for Gauss-level directions. Run from supplement/radii/ or pass verified/."""
from pathlib import Path
from fractions import Fraction as Q
import sys
verified = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]/'verified'
sys.path.insert(0, str(verified.resolve()))
from dataset import FLOAT, W, L, check, digest, radii, read_json, scaled, state
from seed import bounds

lo, hi = bounds()
check(L == 16384 and 2600*hi < 1 < 2700*lo, 'mesh')
g = Q(46, 5)
cross = 4*(28*2700+36)
mixed = (g*g+100)*(2*2700+6)
lower = (g*(3*2600**2-4*g*g)-cross-mixed)/(2*g*g+1)
check(lower > 1088044, 'quotient')
print('strict lower bound', lower, 'floor', int(lower))

def audit(name, data, r):
    check(len(data) == L*FLOAT.size and min(r) > 0, 'interior')
    es = scaled(FLOAT.unpack_from(data, len(data)-FLOAT.size)[18])
    for row in FLOAT.iter_unpack(data):
        t = [scaled(v) for v in row]
        x,y,z,d,a = [t[j]-r[j] for j in range(5)]
        X,Y,Z,D,A = [abs(t[j])+r[j] for j in range(5)]
        det = (x*y-D*D)*z
        check(min(x,y,z,a,det)>0 and 100*a*a*det >= 81*X*X*W**3
              and A*A*W <= 16*det, 'alternating hypotheses')
        check(3*x >= 2*W and 20*y >= 19*W and 10*D <= W
              and 10*max(X,Y,Z,A) <= 11*W, 'metric')
        check(all(abs(t[j])+r[j] <= W for j in [5,6,7])
              and abs(t[8])+r[8] <= 3*W, 'shift and links')
        check(10*(t[9]-r[9]) >= 9*W and 50*(abs(t[10])+r[10]) <= W
              and 5*(abs(t[21])+r[21]) <= 3*W, 'tangent')
        s,v = (abs(t[j])+r[j] for j in (5,6))
        check(a*a*W > X*s*s+2*D*s*v+Y*v*v, 'chart')
        if name.startswith('S'):
            # Gauss error multiplied by W^2 and the numerator of h. The correction
            # to p2 is affine in 1/h and phi1 is fixed positive.
            b = t[21]*t[9]-t[20]*t[10]
            for h in (lo, hi):
                num = 2*h.numerator*b+(t[18]-es)*h.denominator*W
                check(10*abs(num) < 2*h.numerator*t[9]*r[21], 'interior Gauss')
            es = t[18]
    print(name, L, 'sites checked', 'including interior Gauss' if name[0]=='S' else '')

def midpoint_check(n, mid, m, x, e, y, u):
    # At zero-based site 0. Index -1 denotes the last site.
    def iv(data, r, j, i=0):
        c = scaled(FLOAT.unpack_from(data, i*FLOAT.size)[j])
        return Q(c-r[j],W), Q(c+r[j],W)
    def sub(a, b):
        return a[0]-b[1], a[1]-b[0]
    def mul(a, b):
        products = [s*t for s in a for t in b]
        return min(products), max(products)
    def charge(field):
        return sub(mul(field(21),field(9)), mul(field(20),field(10)))
    # G_0 = div E + 2(p2 phi1 - p1 phi2).
    div = mul(sub(iv(mid,m,18),iv(mid,m,18,-1)), (1/hi,1/lo))
    c = charge(lambda j: iv(mid,m,j))
    # For two Gauss-zero endpoints, G_0 at their mean is also
    # -(Delta p2 Delta phi1 - Delta p1 Delta phi2)/2.
    delta = charge(lambda j: sub(iv(y,u,j),iv(x,e,j)))
    threshold = Q(26,10**6)
    check(div[0]+2*c[0] > threshold, 'midpoint box G0')
    check(-delta[1]/2 > threshold, 'zero-pair G0')
    print(f'M{n} G_0 > 26/1000000 on the box and by polarization on Gauss-zero pairs')

x = state(0)
audit('S0', x, radii(1)[0])
for n in range(1,5):
    y = state(n)
    e,u,m,_ = radii(n)
    if n > 1:
        check(e == radii(n-1)[1], 'join')
    mid = b''.join(FLOAT.pack(*((a+b)/2 for a,b in zip(s,t)))
                   for s,t in zip(FLOAT.iter_unpack(x), FLOAT.iter_unpack(y)))
    check(digest(mid) == read_json('centres')[n]['mid'], 'midpoint')
    audit('S'+str(n), y, u)
    audit('M'+str(n), mid, m)
    midpoint_check(n, mid, m, x, e, y, u)
    x = y
