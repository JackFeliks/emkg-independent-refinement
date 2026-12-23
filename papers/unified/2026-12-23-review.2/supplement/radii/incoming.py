"""Check the pointwise input hypotheses for S0 through S3.

Run python3 -IB supplement/radii/incoming.py from the manuscript directory.
An optional argument selects a different copy of the verified directory.
The coordinates and radii are integers in units of 1/W, with W = 2**256.
"""
import sys
from math import isqrt
from pathlib import Path

if len(sys.argv) > 2:
    raise SystemExit("usage: python3 -IB incoming.py [verified_directory]")
base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parents[1] / 'verified'
sys.path.insert(0, str(base.resolve()))
from dataset import D, FLOAT, L, W, binary, check, digest, radii, read_json, scaled, state
from seed import bounds

# Zero-based field indices. The caps below are in thousandths.
MATTER = {7: 27, 8: 2001, 9: 1015, 10: 8, 18: 2001, 19: 121, 20: 1001, 21: 501}
FORWARD = {8: 1002, 9: 2, 10: 8}
WEIGHTS = (1, 1, 1, 2, 4, 2, 2)  # 2|a|^2, counting both xy entries
INV_H = 2609


def incoming(n):
    """Match both ends of each join and the full repeated input radius."""
    r = radii(n+1)[0]
    check(len(r) == D and all(type(t) is int and t > 0 for t in r), 'input radii')
    packed = FLOAT.pack(*map(binary, r))
    hashes = read_json('centres')
    check(digest(packed*L) == hashes[n+1]['old'], 'input radius digest')
    if n:
        check(r == radii(n)[1] and digest(packed) == hashes[n]['radii'], 'radius join')
    rows = [tuple(map(scaled, v)) for v in FLOAT.iter_unpack(state(n))]
    check(len(rows) == L and all(len(v) == D for v in rows), 'state shape')
    return rows, r


def site(left, v, right, r, where):
    lo = [a-b for a, b in zip(v, r)]
    hi = [a+b for a, b in zip(v, r)]
    mag = [max(-a, b) for a, b in zip(lo, hi)]
    x, y, z, _, a = lo[:5]
    X, Y, Z, _, A = hi[:5]
    t, T = max(0, lo[3], -hi[3]), mag[3]

    # Positive definiteness of q - 0.746 I and 1.001 I - q.
    check(1000*min(x, y, z) > 746*W and 1000*max(X, Y, Z) < 1001*W, where+' diagonal')
    check((1000*x-746*W)*(1000*y-746*W) > (1000*T)**2, where+' lower spectrum')
    check((1001*W-1000*X)*(1001*W-1000*Y) > (1000*T)**2, where+' upper spectrum')
    d, U = x*y-T*T, X*Y-t*t  # lower and upper bounds on W^2 times the xy determinant
    check(d > 0 and 858*W < 1000*a <= 1000*A < 1001*W, where+' determinant or lapse')
    check(999**2*A*A*W < 1000**2*d*z and 1000**2*U*Z < 1001**2*a*a*W, where+' v/alpha')
    check(984**2*U*W < 1000**2*a*a*y and 1000**2*A*A*Y < 1001**2*d*W, where+' speed')
    check(10000**2*(mag[5]**2 + mag[6]**2) < 9*W**2, where+' shift')

    check(min(lo[11:14]) > 0 and lo[11]*lo[12] > mag[14]**2, where+' positive momentum')
    check(24*W < 10*sum(lo[11:14]) <= 10*sum(hi[11:14]) < 206*W, where+' trace')
    norm2 = sum(u*u for u in mag[11:14]) + 2*mag[14]**2
    check(100**2*norm2 < 1413**2*W**2, where+' momentum norm')
    check(1000**2*sum(u*u for u in mag[15:18]) < W**2, where+' lapse and shift momenta')
    for k, cap in MATTER.items():
        check(1000*mag[k] < cap*W, where+f' field {k}')
    for k, cap in FORWARD.items():
        gap = max(right[k]+r[k]-lo[k], hi[k]-right[k]+r[k])
        check(1000*INV_H*gap < cap*W, where+f' forward difference {k}')

    # Differences are taken on the whole box. The two neighbors contribute
    # 2r to each numerator. The center contributes a further 2r to Z.
    ds = zs = 0
    for k, w in enumerate(WEIGHTS):
        ds += w*(abs(right[k]-left[k])+2*r[k])**2
        zs += w*(abs(right[k]+left[k]-2*v[k])+4*r[k])**2
    return ds, zs


def scan(n):
    rows, r = incoming(n)
    ds = zs = 0
    for i, v in enumerate(rows):
        d, z = site(rows[i-1], v, rows[(i+1) % L], r, f'S{n} site {i}')
        ds, zs = max(ds, d), max(zs, z)
    # The denominator 8 combines the weights above with (2h)^2.
    for name, value, cap in (('Da', ds, 167), ('Za', zs, 1)):
        num, den = value*INV_H**2, 8*W**2
        check(1000**2*num < cap**2*den, f'S{n} {name}')
        upper = 1 + isqrt((10**12*num)//den)
        print(f'S{n}  |{name}| < {upper//10**6}.{upper%10**6:06d}')


if __name__ == '__main__':
    check((L, D, W) == (16384, 22, 2**256) and bounds()[0]*INV_H > 1, 'grid')
    packets = read_json('witness')
    check(len(packets) == 4 and len(read_json('centres')) == 5, 'record count')
    for n, packet in enumerate(packets):
        check(packet['n'] == n+1 and packet['sites'] == L, 'step and site count')
        scan(n)
    print(f'PASS. All {4*L} site boxes satisfy the input inequalities.')
