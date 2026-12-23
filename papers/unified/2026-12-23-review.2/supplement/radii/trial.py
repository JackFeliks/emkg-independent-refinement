"""Exact chart and size tests for the four larger trial boxes, plus controls."""
from fractions import Fraction as Q
import math
from pathlib import Path
import sys
from unittest.mock import patch

here = Path(__file__).resolve().parent
sys.path[:0] = [str(here.parent / 'verified'), str(here)]
from dataset import D, L, ROW, SCALE, W, check, compact, radii, read_json, state
from verify import integers, rows
import optimal


def chart(points, width, scale):
    a, b, c, d, e, f, g = width[:7]
    n = 0
    for point in points:
        x, y, z, t, alpha, u, v = point[:7]
        p, q, r = abs(t) + d, abs(u) + f, abs(v) + g
        det = (x-a)*(y-b) - p*p
        gap = (alpha-e)**2*scale - ((x+a)*q*q + 2*p*q*r + (y+b)*r*r)
        check(min(x-a, y-b, z-c, alpha-e, det, gap) > 0, 'trial chart')
        n += 1
    check(n == L, 'chart length')


def reject(reason, test, *args):
    try:
        test(*args)
    except ValueError as exc:
        if str(exc) != reason:
            raise
        return
    raise ArithmeticError('missed control ' + reason)


def check_sums(packet, u):
    table = read_json('exact1')
    data = bytearray(compact(1, table['raw_sha256']))
    # Keep the linear maximum unchanged. The new image sum cannot fit
    # in uint16. A wrapping implementation would see zero or one.
    j = next(i for i, row in enumerate(ROW.iter_unpack(data))
             if sum(row[:D]) > 1 and sum(row) < SCALE-12 and
             i//D not in table['rows'][i % D]['where'][:2])
    pos = j*ROW.size
    linear = ROW.unpack_from(data, pos)[:D]
    for total in (SCALE, SCALE+1):
        ROW.pack_into(data, pos, *linear, total-sum(linear))
        check(sum(ROW.unpack_from(data, pos)) == total, 'control construction')
        with patch('verify.compact', return_value=data):
            reject('rounded row maxima', rows, 1, packet, u, read_json('summary')[0])


def main():
    incoming = radii(1)[0]
    x = integers(state(0))
    for n, lower in enumerate((336, 68, 6, 2), 1):
        packet = read_json('witness')[n-1]
        old, u, _, _ = radii(n)
        check(old == incoming and min(old + u) > 0, 'join')
        y = integers(state(n))
        weight = Q(packet['guard'][4], W)
        weights = [weight]*11 + [Q(1)]*11
        radius = max(Q(v, W)/w for v, w in zip(old, weights, strict=True))
        bound = Q(packet['guard'][5], W)
        check(radius <= bound == Q(math.nextafter(float(radius), math.inf)),
              'incoming radius')
        rho = Q(read_json(f'exact{n}')['outer'])
        check(rho == Q(max(1.e-5, 20.*float(bound))), 'trial radius')
        outer = [W*rho*w for w in weights]
        check(all(z.denominator == 1 for z in outer), 'exact scaling')
        outer = [int(z) for z in outer]
        factor = min(Q(a, b) for a, b in zip(outer, u, strict=True))
        check(lower < factor < lower+1, 'radius comparison')
        chart(y, outer, W)
        mid = (tuple(a+b for a, b in zip(p[:7], q[:7]))
               for p, q in zip(x, y, strict=True))
        chart(mid, [a+b for a, b in zip(old, outer, strict=True)], 2*W)
        print(n, 'minimum trial/inner ratio in', (lower, lower+1))
        if n == 1:
            reject('trial chart', chart, y, [y[0][0]]+outer[1:], W)
            check_sums(packet, u)
        policy = optimal.SITE[n-1]
        with patch.object(optimal, 'SITE', optimal.SITE[:n-1] +
                          [[0]+policy[1:]] + optimal.SITE[n:]):
            reject('nonmaximizing policy', optimal.verify, n)
        x, incoming = y, u
    print('Four trial and four midpoint charts passed. Boundary, overflow and site controls rejected.')


if __name__ == '__main__':
    main()

