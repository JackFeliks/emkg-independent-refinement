"""Sharp bounds for the actual centered difference of the squared speed.

Install as supplement/radii/flux.py beside ../verified or supply a path to
the verified directory. Python 3.12 standard library only. Nothing is written.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

if len(sys.argv) > 2:
    raise SystemExit("usage: python3 -IB flux.py [verified_directory]")
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parents[1] / 'verified'
sys.path.insert(0, str(base.resolve()))
from dataset import FLOAT, L, W, check, digest, radii, read_json, scaled, state
from seed import bounds

SLOTS = 0, 1, 3, 4                   # xx, yy, xy, lapse
HLO, HHI = bounds()
# Zero-based high and low sites, strict excess in units of 10^-12.
CASES = {1: (2639, 2641, 28), 2: (986, 984, 169)}


def speed(x, y, z, a, scale):
    """Integer coordinates in units of 1/scale. Return a rational pair."""
    det = x*y-z*z
    check(min(x, y, a, det) > 0, 'speed domain')
    return a*a*y, scale*det


def limits(q, radius, scale):
    x, y, z, a = q
    rx, ry, rz, ra = radius
    # a^2/(x-z^2/y) increases with a and |z| and decreases with x,y.
    # Positivity of the determinant in the worst corner checks the full box.
    return (speed(x+rx, y+ry, max(0, abs(z)-rz), a-ra, scale),
            speed(x-rx, y-ry, abs(z)+rz, a+ra, scale))


def sup(intervals):
    """Disjoint neighbors vary independently. The larger value may be on either side."""
    check(len(intervals) == L and L > 2, 'periodic cycle')
    num, den, site, orientation = 0, 1, 0, 1
    for i in range(L):
        for s in (-1, 1):
            a, b = intervals[(i+s) % L][1]
            c, d = intervals[(i-s) % L][0]
            if (a*d-c*b)*den > num*b*d:
                num, den, site, orientation = a*d-c*b, b*d, i, s
    gap = Q(num, den)
    return gap/(2*HHI), gap/(2*HLO), site, orientation


def diagnostic(rec, dc):
    mp, jet = rec['mpfi'], rec['check']
    lam, c, q0, c0 = (Q(mp[k]) for k in ('Lam_max_hi','C_coeff_hi','Q_quad_full_hi','c0_lo'))
    r, qq, qp, db = (Q(jet[k]) for k in ('max_ref','max_qq','max_qP','max_bx'))
    check(c0 > 0, 'coercivity input')
    return (lam*((c+1)*r+qq)/Q(46,5) + lam*(qp+54) + (dc+db)/2 + q0)/c0


def places(v, digits, up=False):
    p = 10**digits
    n = -((-v*p)//1) if up else v*p//1
    return f'{n//p}.{n%p:0{digits}d}'


def report(key, intervals):
    lo, hi, i, s = sup(intervals)
    rec = read_json(key+'_conservative')
    old = Q(rec['check']['max_dc'])
    check(places(lo,18) == places(hi,18), 'inconclusive enclosure')
    check((lo > old) if key in ('M1','M2') else (hi <= old), 'unexpected comparison')
    check(diagnostic(rec,old) == Q(rec['ratio_exact']) <= Q(rec['ratio_hi']) < 100,
          'recorded ratio')
    cap = Q('65.302754' if key.startswith('S') else '64.846446')
    corrected = diagnostic(rec,hi)
    check(corrected < cap, 'recomputed diagnostic')
    print(key, i, s, 'sup floor', places(lo,18), 'exceeds record', lo > old,
          'new ratio upper', places(corrected,12,True))
    return lo, hi, old


def slots(row):
    return tuple(scaled(row[j]) for j in SLOTS)


def process(n, x, y):
    e, u, m, _ = radii(n)
    check(min(e+u+m) > 0, 'nondegenerate radii')
    er, ur, mr = [tuple(r[j] for j in SLOTS) for r in (e,u,m)]
    pr = tuple(v+w for v,w in zip(er,ur))
    # Recreate the stored midpoint using the recorded binary64 convention.
    mid = b''.join(FLOAT.pack(*((a+b)/2 for a,b in zip(left,right)))
                   for left,right in zip(FLOAT.iter_unpack(x), FLOAT.iter_unpack(y), strict=True))
    check(digest(mid) == read_json('centres')[n]['mid'], 'midpoint digest')
    ends, mids, pairs = [], [], []
    for left,right,stored in zip(*map(FLOAT.iter_unpack,(x,y,mid)), strict=True):
        a,b,c = map(slots,(left,right,stored))
        pair = tuple(v+w for v,w in zip(a,b))
        check(all(abs(t-2*z)+r <= 2*d for t,z,r,d in zip(pair,c,pr,mr)),
              'midpoint containment in speed coordinates')
        ends.append(limits(b,ur,W))
        mids.append(limits(c,mr,W))
        # The exact half-sum of endpoint intervals has denominator 2W.
        pairs.append(limits(pair,pr,2*W))
    report(f'S{n}', ends)
    _, outer, old = report(f'M{n}', mids)
    lo, hi, i, s = sup(pairs)
    check(hi <= outer, 'half-sum upper comparison')
    if n in CASES:
        high, low, threshold = CASES[n]
        check((i+s, i-s) == (high, low), 'maximizing neighbors')
        # Construct two actual endpoint states. Perturb only four fields
        # at each named site, using the same signs at both time levels.
        def explicit(site, direction):
            rows = [slots(FLOAT.unpack_from(v, site*FLOAT.size)) for v in (x,y)]
            point = [a+b+direction*t*r for a,b,t,r in zip(*rows,(-1,-1,-1,1),pr)]
            return Q(*speed(*point,2*W))
        val = (explicit(high,1)-explicit(low,-1))/(2*HHI)
        check(val == lo and val > old+Q(threshold,10**12), 'strict pair witness')
        print('  pair', high, low, 'excess above record >', places(val-old,18))
    else:
        check(hi <= old, 'unexpected half-sum failure')


if __name__ == '__main__':
    check(L == 16384, 'grid')
    x = state(0)
    for n in range(1,5):
        y = state(n)
        process(n,x,y)
        x = y
