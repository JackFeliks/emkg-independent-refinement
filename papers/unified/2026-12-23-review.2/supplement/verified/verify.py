#!/usr/bin/env python3
"""Check all archived integer rows, charts, seed, jumps and energy arithmetic."""
from fractions import Fraction as Q

from dataset import (D, FLOAT, L, ROW, SCALE, W, binary, check, compact, digest,
                     radii, read_json, scaled, state)
from seed import bounds, machin, verify_seed


def integers(raw):
    return [tuple(map(scaled, row)) for row in FLOAT.iter_unpack(raw)]


def chart(centres,widths):
    # For q, alpha, beta stored on scale W, take lower bounds for the
    # positive diagonal factors and upper bounds on all terms subtracted.
    a,b,c,d,e,f,g = widths[:7]
    for i,point in enumerate(centres):
        x,y,z,t,h,u,v = point[:7]
        p,q,r = abs(t)+d,abs(u)+f,abs(v)+g
        det = (x-a)*(y-b)-p*p
        lapse = (h-e)**2*W - ((x+a)*q*q + 2*p*q*r + (y+b)*r*r)
        check(min(x-a,z-c,h-e,det,lapse) > 0, f'chart at site {i}')
        # Squared inequalities for alpha*sqrt(det q)/q_xx and alpha/sqrt(det q).
        volume2 = det*(z-c)
        check(100*(h-e)**2*volume2 >= 81*(x+a)**2*W**3, 'scalar stiffness')
        check((h+e)**2*W <= 16*volume2, 'scalar kinetic bound')
        check(abs(point[7])+widths[7] <= W, 'x-link bound')


def midpoint(n,x,y,old,u,width,errors):
    hashes = read_json('centres')[n]
    check(digest(FLOAT.pack(*map(binary,old))*L) == hashes['old'], 'old widths')
    check(digest(FLOAT.pack(*map(binary,u))) == hashes['radii'], 'output widths')
    # Reconstruct the binary64 midpoint from the archived endpoints.
    # This operation supplies data only. Its result has a stored digest,
    # and the subsequent midpoint errors are evaluated in integer arithmetic.
    a = FLOAT.iter_unpack(state(n-1))
    b = FLOAT.iter_unpack(state(n))
    raw = b''.join(FLOAT.pack(*((r+s)*0.5 for r,s in zip(v,w)))
                   for v,w in zip(a,b,strict=True))
    check(digest(raw) == hashes['mid'], 'midpoint digest')
    m = integers(raw)
    chart(m,width)
    for j in range(D):
        defect = max(abs(p[j]+q[j]-2*t[j]) for p,q,t in zip(x,y,m,strict=True))
        check(defect == errors[j] and old[j] + u[j] + defect <= 2*width[j],
              f'midpoint field {j}')


def star(v):
    return sum(a*a for a in v)+v[3]*v[3]


def jump(x,y,guard,old,u):
    pi_n,pi_d,h,s,w,e,r,m,alpha,upper,budget,direct,derivative = guard
    check(all(type(z) is int and z >= 0 for z in guard), 'nonnegative data')
    check(Q(pi_n,pi_d) == machin(14)[0], 'Machin lower endpoint')
    check(0 < Q(h,W) <= 2*Q(pi_n,pi_d)/L <= bounds()[0], 'mesh bound')
    check(0 < w <= W and s*s <= h*W and budget**2*200 <= 200*s*W+W*W, 'budget')
    check(alpha**2 >= 8*W*W and alpha**2*h*h >= 32*w*w*W*W, 'Lipschitz bound')
    weights = [w]*11+[W]*11
    for j,t in enumerate(weights):
        check(0 < old[j]*W <= e*t and 0 < u[j]*W <= r*t, 'weighted radius')
    z = [tuple(b-a for a,b in zip(p,q)) for p,q in zip(x,y)]
    value = diff = 0
    for i,a in enumerate(z):
        left,right = z[i-1],z[(i+1)%L]
        matter = max(map(abs,a[7:11]+a[18:]))
        value = max(value, 4*star(a[:7]), 4*star(a[11:18]), 4*matter*matter)
        centred = [right[j]-left[j] for j in range(7)]
        rough = [right[j]+left[j]-2*a[j] for j in range(7)]
        edge = max(abs(right[j]-a[j]) for j in (8,9,10))
        diff = max(diff, star(centred), star(rough), 4*edge*edge)
    check((direct,derivative) == (value,diff), 'seven-slot maxima')
    check(4*m*m >= value and 4*m*m*h*h >= diff*W*W, 'centre jump')
    check(m*W + alpha*(e+r) <= upper*W < budget*W, 'strict jump bound')
    return Q(upper,W), Q(budget,W)


def energy(key,packet):
    data = read_json(key+'_conservative')
    pivots = read_json('pivots')[key]
    iv,jet = data['mpfi'],data['check']
    check(data['label'] == key and iv['pad_override'] == -1 and jet['shift'] == 27,
          'diagnostic settings')
    check(pivots['sites'] == iv['sites'] == jet['sites'] == L, 'site counts')
    check(pivots['pivots'] == L*D and len(pivots['minima']) == D, 'pivot counts')
    check(min(pivots['minima']) == jet['min_pivot'] > 0, 'column minima')
    entries = [iv['Lam_max_hi'],iv['C_coeff_hi'],jet['max_ref'],jet['max_qq'],
               jet['max_qP'],jet['max_dc'],jet['max_bx'],iv['Q_quad_full_hi'],
               iv['c0_lo'],data['ratio_hi'],jet['min_pivot']]
    check([*map(scaled,entries), L,L*D,list(map(scaled,pivots['minima']))] == packet,
          'energy packet')
    lam,c,ref,qq,qp,dc,bx,quad,c0,reported,pmin = map(Q,entries)
    check(min(entries) >= 0 and c0 > 0 and lam > 0, 'diagnostic signs')
    numerator = lam*((c+1)*ref+qq)/Q(46,5)+lam*(qp+54)+(dc+bx)/2+quad
    check(numerator <= Q(data['D0_hi']), 'diagnostic numerator')
    check(numerator/c0 == Q(data['ratio_exact']) <= reported < 100, 'diagnostic ratio')
    return reported, pmin


def ceil(q):
    return -((-q.numerator)//q.denominator)


def rows(n,packet,u,summary):
    table = read_json(f'exact{n}')
    check(table['n'] == n and table['shape'] == [L,D,D+1], 'table size')
    vector = table['vector']
    check(len(vector) == 28 and list(map(scaled,vector[6:])) == u, 'radii')
    q = Q(packet['q'],W)
    check(q == Q(vector[3]) == Q(summary['q']) < 1, 'q')
    data = compact(n,table['raw_sha256'])
    peak = full = 0
    for row in ROW.iter_unpack(data):
        t = sum(row[:D])
        peak = max(peak,t)
        full = max(full,t + row[D])
    check(peak == summary['q16'] < SCALE and full == summary['image16'] < SCALE,
          'rounded row maxima')
    w = packet['guard'][4]
    check(len(table['rows']) == D, 'number of fields')
    for j,record in enumerate(table['rows']):
        den = 1 << record['scale_bits']
        weight = Q(w,W) if j < 11 else Q(1)
        check(record['j'] == j and Q(record['u'],den) == Q(u[j],W)
              <= weight*Q(table['outer']), 'outer radius')
        check(0 <= record['t'] <= record['total'] < record['u'] and
              0 <= record['rhs'] <= record['total'], 'recorded field bounds')
        check(Q(record['t'],record['u']) == Q(record['q']) <= q and
              Q(record['total'],record['u']) == Q(record['ratio']), 'row ratios')
        for role,site in zip(('t','total'),record['where'][:2],strict=True):
            check(0 <= site < L,'site')
            coeffs = [Q(float.fromhex(v)) for v in record['coefs_'+role]]
            check(len(coeffs) == D+1 and min(coeffs) >= 0, 'coefficient sign')
            products = [a*v/u[j] for a,v in zip(coeffs,u+[W],strict=True)]
            scaled_cells = tuple(ceil(SCALE*p) for p in products)
            check(scaled_cells == ROW.unpack_from(data,(site*D+j)*ROW.size),
                  'coefficient ceilings at extremal role')
            result = sum(products[:D] if role == 't' else products)
            check(result == Q(record[role],record['u']), 'exact selected sum')
    t = max(Q(v['q']) for v in table['rows'])
    f = max(Q(v['ratio']) for v in table['rows'])
    check(t == Q(summary['max_t_exact']) <= Q(peak,SCALE), 'recorded contraction')
    check(f == Q(summary['max_image_exact']) <= Q(full,SCALE), 'recorded image')
    return peak,full


def decimal(q, places=9, upwards=True):
    # Produce directed decimal bounds for display without using float().
    factor = 10**places
    z = ceil(q*factor) if upwards else -ceil(-q*factor)
    return f'{z//factor}.{z%factor:0{places}d}'


def main():
    packets = read_json('witness')
    summaries = read_json('summary')
    check(len(packets) == len(summaries) == 4,'packet count')
    x = integers(state(0))
    previous = radii(1)[0]
    chart(x,previous)
    worst = verify_seed(x,previous)
    print('Initial box contains the magnetic seed. Worst fractional radius <=',
          decimal(worst),flush=True)
    print('n  q16   image16   jump upper   budget lower   S upper       M upper')
    for n,(p,s) in enumerate(zip(packets,summaries),1):
        check(p['n'] == s['step'] == n and p['sites'] == L, 'metadata')
        old,u,m,defect = radii(n)
        check(old == previous, 'consecutive radii')
        y = integers(state(n))
        chart(y,u)
        midpoint(n,x,y,old,u,m,defect)
        j,b = jump(x,y,p['guard'],old,u)
        check(j == Q(s['jump_upper']) and b == Q(s['budget_lower']), 'jump summary')
        q16,f16 = rows(n,p,u,s)
        indicators = []
        for key in ('S','M'):
            ratio,pivot = energy(key+str(n),p[key])
            check(ratio == Q(s[key.lower()+'_ratio_hi']) and
                  pivot == Q(s[key.lower()+'_min_pivot']), 'diagnostic summary')
            indicators.append(decimal(ratio))
        print(n,q16,f16,decimal(j),decimal(b,upwards=False),*indicators,sep='  ',flush=True)
        previous,x = u,y
    gamma = Q(46,5)
    hu = bounds()[1]
    check(hu < Q(1,1000) and 1-hu*hu/2 >= Q(19,20), 'cosine lower bound')
    check(4*Q(9,10)*Q(19,20)**2 >= 3, 'stiffness factor')
    obstruction = (3/hu**2-4*gamma**2)/(2*gamma)
    check(obstruction > 10**6, 'alternating-mode lower bound')
    print('Full Jacobian log norm in the centred graph metric exceeds',
          decimal(obstruction,places=3,upwards=False), 'on all nine boxes.')
    print('PASS. Integer row numerators use denominator 65536.')
    print('All 1,441,792 compact rows and midpoint coordinates checked.')
    print('A dynamical conclusion requires valid enclosures of the intended operator.')
    print('Energy indicators are arithmetic tests of supplied inputs.')


if __name__ == '__main__':
    main()
