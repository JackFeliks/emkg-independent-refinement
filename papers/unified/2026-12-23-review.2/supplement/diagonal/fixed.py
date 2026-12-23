"""Formal power series at the fixed isotropic input, projected and full derivatives."""
from sympy import symbols, Rational as R, diff, Poly, QQ, binomial
q,b,a,s,u,p,k = symbols('q b a s u p k')
v = q**R(3,2)
H = 3*a/v*(3*(q*b)**2-(3*q*b)**2/2-a*s*3*q*b/2+a*a*s*s/8)+a*p*p/(2*v)+a*v*u*u/8
raw = diff(H,a)
D = raw.subs(s,0)
# The isotropic restriction of the trace pairing is three times the scalar pairing.
f = [diff(H,b)/3,-diff(H,q)/3,diff(H,s),-raw,diff(H,p),-diff(H,u)]
x = [1,-R(1,3),1,0,2,0]
names = [q,b,a,s,u,p]
mod = Poly(k**5,k,domain=QQ)
def trunc(z):
    return Poly(z,k,domain=QQ).rem(mod).as_expr()
def evaluate(expr, point):
    ans = 0
    for term in expr.expand().as_ordered_terms():
        powers = term.as_powers_dict()
        t = term.subs(dict.fromkeys(names,1))
        for var, val in zip(names, point):
            if var not in powers:
                continue
            r = powers[var]
            if var == q:
                z = sum(binomial(r,i)*(val-1)**i for i in range(5))
            else:
                z = val**r
            t = trunc(t*trunc(z))
        ans += t
    return trunc(ans)
m = list(x)
for step in range(4):
    m = [trunc(z+k*evaluate(w,m)/2) for z,w in zip(x,f)]
y = [2*v-z for v,z in zip(m,x)]
for lhs,z,w in zip(y,x,f):
    if trunc(lhs-z-k*evaluate(w,m)) != 0:
        raise ValueError('midpoint')
for key,vv in [('mid',m),('end',y)]:
    print(key, vv, 'projected', evaluate(D,vv), 'full', evaluate(raw,vv))
for expr in [D,raw]:
    if trunc(evaluate(expr,y)).coeff(k,3) != -R(1,16) or evaluate(expr,y).as_poly(k).nth(0) != 0:
        raise ValueError('coefficient')
    if any(evaluate(expr,y).coeff(k,i) for i in (1,2)):
        raise ValueError('lower orders')
if any(y[3].coeff(k,i) for i in range(4)):
    raise ValueError('primary momentum')
# The cubic term alone cannot distinguish the lapse driver or two densities.
for label, value, order, target in [
    ('endpoint lapse', y[2], 1, R(3, 2)),
    ('midpoint projection', evaluate(D,m), 3, R(1, 16)),
    ('primary momentum', y[3], 4, -R(1, 16)),
    ('projected quartic', evaluate(D,y), 4, -R(9, 64)),
    ('full quartic', evaluate(raw,y), 4, -R(21, 64)),
]:
    if trunc(value).coeff(k, order) != target:
        raise ValueError(label)
