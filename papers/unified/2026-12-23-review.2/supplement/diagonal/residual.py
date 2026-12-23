"""One accepted root of the full 18-coordinate system, checked by exact reduction.

The interval selects a root. Signs, derivative, determinant, all residuals,
the increment and two controls are derived here from the equations.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import platform
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
draft = Path(__file__).resolve().parents[2]
certificate = draft / "supplement/elimination/certificate.json"
assert sha256(certificate.read_bytes()).hexdigest() == "0898e02e4ac37f40b83925cab5ae6a846ab8d50a8e7d088e138660c4a32482a5"
print("Python", platform.python_version(), "SymPy", sp.__version__)

R = sp.Rational
k, L = R(1,10), 8192
idx = [(0,0), (1,1), (2,2), (0,1), (0,2), (1,2)]
def sym(entries):
    a,b,c,d,e,f = entries
    return sp.Matrix([[a,d,e], [d,b,f], [e,f,c]])
def components(M):
    assert M.is_symmetric()
    return tuple(M[i,j] for i,j in idx)
def variables(stem):
    return tuple(sp.Symbol(stem + str(i+1) + str(j+1), real=True) for i,j in idx)

Qx, Mx = variables("q"), variables("pi")
q, m = sym(Qx), sym(Mx)
alpha,s,ph1,ph2,p1,p2 = rest = sp.symbols("alpha s phi1 phi2 p1 p2", real=True)
X = Qx + Mx + rest
names = [str(x) for x in X]
assert len(X) == len(set(X)) == 18
kappa, mu = 3, R(1,2)
w = sp.Symbol("w", positive=True)
det = q.det()
v = sp.sqrt(det)
tau = sp.trace(q*m)
W = alpha*v*mu**2*(ph1**2+ph2**2)/2
H = kappa*alpha/v * (sp.trace((q*m)**2) - tau**2/2 - alpha*s*tau/2
                       + alpha**2*s**2/8) + alpha*(p1**2+p2**2)/(2*v) + W

# Differentiate with the genuine square root first. No diagonal restrictions.
raw = [sp.diff(H,x) for x in X]
basis_norm2 = [sp.trace(q.diff(x)**2) for x in Qx] + [sp.trace(m.diff(x)**2) for x in Mx] + [1]*6
assert basis_norm2 == [1,1,1,2,2,2]*2 + [1]*6
grad = [d/t for d,t in zip(raw, basis_norm2)]
def field(g):
    return g[6:12] + [-d for d in g[:6]] + [g[13], -g[12], g[16], g[17], -g[14], -g[15]]
f = field(grad)
assert len(f) == 18

# Controls use the two matrix expressions as comparators, never as f.
def fixture(label,Q,M):
    assert all(Q[:i,:i].det()>0 for i in range(1,4))
    point = dict(zip(X, components(Q) + components(M) + (1,4,2,0,4,0)))
    vol, energy, potential, D = [u.xreplace(point) for u in (v,H,W,tau+alpha*s/2)]
    assert vol == 2
    formula = (3/vol*(2*M*Q*M-D*M) + (2*potential-energy)/2 * Q.inv(),
               3/vol*(2*Q*M*Q-D*Q))
    actual, faulty = [[sym([a.xreplace(point) for a in vec[i:i+6]]) for i in (0,6)]
                      for vec in (grad, raw)]
    print(label, "H", energy, "D", D, "W", potential)
    print(label, "q and pi gradients", *(g.tolist() for g in actual))
    print(label, "raw minus gradient in independent order", *[components(b-a) for a,b in zip(actual,faulty)])
    for i, block in enumerate((Qx,Mx)):
        assert actual[i] == formula[i]
        # Independent directional differentiation before evaluating t=0.
        E = sp.Matrix([[0,1,0],[1,0,0],[0,0,0]])
        t = sp.Symbol("epsilon")
        perturbed = dict(point)
        perturbed[block[3]] += t
        direct = sp.diff(H.xreplace(perturbed), t).subs(t,0)
        assert direct == sp.trace(actual[i]*E)
        print(label, ["q","pi"][i], "direction12", direct, "wrong contraction", sp.trace(faulty[i]*E))
    if label == "diagonal":
        assert (energy,D,potential)==(R(23,4),3,1)
        assert actual == [sp.diag(-R(27,8),-R(15,8),-R(15,32)), sp.diag(-R(3,2),-R(9,2),-18)]
        assert faulty == actual
    else:
        assert Q*M != M*Q
        for good,bad in zip(actual,faulty):
            for i,j in idx[3:]:
                assert bad[i,j] == 2*good[i,j] and bad[i,j] != good[i,j]
fixture("diagonal", sp.diag(1,1,4), sp.diag(1,0,0))
fixture("noncommuting", sp.Matrix([[1,1,1],[1,2,3],[1,3,9]]),
        sp.Matrix([[1,-1,2],[-1,0,1],[2,1,-1]]))
print("PASS matrix gradient comparisons. Unhalved coordinate derivative mutation detected on all 6 off-diagonal entries.")

# Derive only the specialized univariate polynomial using the printed A and V.
z,b = sp.symbols("z b", real=True)
d = 1 - k/(2*z)
t = 1 + z**2/4
A = b**2/4 + (2*d+1)*b - d**2 - 2*d/3 - z**2/t
V = d**2/2 + 2*d/3 - 3*d*b/4 + z**2*(z**2/4-R(1,2))/t**2
B = V**2-z**2*(1-b)
K = sp.QQ.frac_field(z)
linear = sp.Poly(B,b,domain=K).rem(sp.Poly(A,b,domain=K))
assert linear.degree() == 1
H1,I = linear.all_coeffs()
expression = sp.cancel(I**2/4-(2*d+1)*I*H1-(d**2+2*d/3+z**2/t)*H1**2)
def poly(a):
    return sp.Poly(a,z,domain=sp.QQ)
P = poly(expression.as_numer_denom()[0]).primitive()[1]
if P.LC() < 0:
    P = -P
assert P.degree()==28
print("P integer coefficients, descending and primitive with positive lead", P.all_coeffs())

# The certificate supplies the targeted interval. Its labels are queried only to select the record.
table = json.loads(certificate.read_text())["samples"]["1/10"]
assert table["L"] == L
(a0, a1), = [(R(r["z"][0]),R(r["z"][1])) for r in table["roots"] if r.get("accept") is True]
assert k/2 < a0 < a1 < 1

class Box:
    """Closed rational intervals. Never rounded in a comparison."""
    def __init__(self,a,b=None):
        self.lo, self.hi = R(a), R(a if b is None else b)
        assert self.lo <= self.hi
    def __add__(self,other):
        return Box(self.lo+other.lo,self.hi+other.hi)
    def __neg__(self):
        return Box(-self.hi,-self.lo)
    def __mul__(self,other):
        parts = [a*b for a in (self.lo,self.hi) for b in (other.lo,other.hi)]
        return Box(min(parts), max(parts))
    def inv(self):
        assert self.sign()!=0
        return Box(1/self.hi,1/self.lo)
    def sign(self):
        return 1 if self.lo>0 else -1 if self.hi<0 else 0
    def outward(self,digits=16):
        scale = 10**digits
        return f"[{sp.floor(self.lo*scale)}, {sp.ceiling(self.hi*scale)}] / 10^{digits}"
def horner(p,bx):
    value = Box(0)
    for c in p.all_coeffs():
        value = value*bx + Box(c)
    return value

ix = Box(a0,a1)
ends = [sp.sign(P.eval(pt)) for pt in (a0,a1)]
slope = horner(P.diff(),ix)
assert ends[0]*ends[1] == -1 and slope.sign() != 0
print("z in", a0, a1, "end signs", ends, "derivative sign throughout", slope.sign())
print("PASS exactly one simple root in this interval, using continuity and strict monotonicity.")

@lru_cache(None)
def inverse(p):
    u = p.invert(P)
    assert (p*u).rem(P) == poly(1)
    return u

class Value:
    """A remainder in QQ[z]/P plus an enclosure at the specified real root."""
    def __init__(self,p,region):
        self.p, self.region = p, region
    @staticmethod
    def of(x):
        return x if isinstance(x,Value) else Value(poly(x), Box(x))
    def __neg__(self):
        return Value(-self.p,-self.region)
    def __add__(self,x):
        x=Value.of(x)
        return Value(self.p+x.p,self.region+x.region)
    __radd__=__add__
    def __sub__(self,x):
        return self + (-Value.of(x))
    def __rsub__(self,x):
        return (-self) + x
    def __mul__(self,x):
        x=Value.of(x)
        return Value((self.p*x.p).rem(P),self.region*x.region)
    __rmul__=__mul__
    def inv(self):
        y = self.region.inv()
        return Value(inverse(self.p),y)
    def __truediv__(self,x):
        return self*Value.of(x).inv()
    def __rtruediv__(self,x):
        return self.inv()*x
    def __pow__(self,n):
        n = int(n)
        if n<0:
            return self.inv()**(-n)
        if n==0:
            return Value.of(1)
        if n==1:
            return self
        t = self**(n//2)
        return t*t if n%2==0 else t*t*self
    def zero(self):
        if self.p.is_zero:
            assert self.region.sign() == 0
            return True
        return False

def evaluate(exprs, substitutions):
    @lru_cache(None)
    def walk(e):
        if e.is_Symbol:
            return substitutions[e]
        if e.is_Rational:
            return Value.of(e)
        if e.is_Add or e.is_Mul:
            val = Value.of(0 if e.is_Add else 1)
            for arg in e.args:
                val = val+walk(arg) if e.is_Add else val*walk(arg)
            return val
        if e.is_Pow and e.exp.is_Integer:
            return walk(e.base)**int(e.exp)
        raise ValueError(f"Unresolved expression {e}")
    return tuple(walk(e) for e in exprs)

Z = Value(poly(z),ix)
hh, ii, dd, tt = evaluate([H1,I,d,t],{z:Z})
bb = -ii/hh
aa, vv, bsquared = evaluate([A,V,B], {z:Z,b:bb})
assert aa.zero() and bsquared.zero()
assert -1 < bb.region.lo < bb.region.hi < 1 and vv.region.sign()==1
# Reconstruction from z,b. Verify the rationalized square root against the original determinant.
vol = (Z/vv)**3
q0 = 1/(1-bb)
al = 2*Z/k
S = 3*bb
eta = dd-S/2
sm = vol*eta/(3*Z*al)
mom = vol*(bb-S/2-dd)/(6*Z*q0)
ph = 2/tt
pm = -vol*Z/(2*tt)
zero=Value.of(0)
u = [q0]*3+[zero]*3+[mom]*3+[zero]*3+[al,sm,ph,zero,pm,zero]
x = list(map(Value.of,[1]*3+[0]*3+[-R(1,3)]*3+[0]*3+[1,0,2,0,0,0]))
assert len(x)==len(u)==18
y = [2*j-i for i,j in zip(x,u)]
assert all(state[j].region.sign()==1 for state in (x,u,y) for j in (0,1,2,12))
for label,val in (("z",Z),("H coefficient",hh),("b",bb),("V",vv),("v",vol),
                  ("q_mid",q0),("pi_mid",mom),("alpha_mid",al),("s_mid",sm),("phi1_mid",ph),
                  ("p1_mid",pm),("q_end",y[0]),("alpha_end",y[12])):
    print(label,val.region.outward())
det_u, = evaluate([det],dict(zip(X,u)))
assert (vol**2-det_u).zero() and vol.region.sign()==1
assert ((-vol)**2-det_u).zero() and (-vol).region.sign()==-1
assert (vv**2 - Z**2*(1-bb)).zero()
print("PASS A=B=0, V>0, endpoint and midpoint admissible. Negative volume satisfies square but fails sign.")

# Every replacement happens AFTER differentiation. Verify its reversal before using it.
def replace_volume(e):
    g = e.xreplace({det:w**2})
    assert sp.cancel(g.xreplace({w:v})-e) == 0
    return g
rational_field = [replace_volume(a) for a in f]
def residual(y1):
    mid = [(a+b)/2 for a,b in zip(x,y1)]
    params = dict(zip(X,mid))
    det_check, = evaluate([det],params)
    assert (vol**2-det_check).zero() and vol.region.sign()==1
    params[w] = vol
    ff = evaluate(rational_field,params)
    return [b-a-k*c for a,b,c in zip(x,y1,ff)]
def slots(endpoint):
    r = [b-a for a,b in zip(x,endpoint)]
    # Visit BOTH triangles for each matrix, as required by the Frobenius norm.
    def frob2(entries):
        mat = [[entries[idx.index((min(i,j),max(i,j)))] for j in range(3)] for i in range(3)]
        return sum(a*a for row in mat for a in row)
    return [frob2(r[:6])+r[12]**2, frob2(r[6:12])+r[13]**2,
            r[14]**2+r[15]**2, r[16]**2+r[17]**2]
wrong = y.copy()
wrong[16] = -wrong[16]  # seed p1=0
assert all((a-b).zero() for a,b in zip(slots(y),slots(wrong)))
bad = residual(wrong)
failed = [names[i] for i,a in enumerate(bad) if not a.zero()]
assert failed == ["phi1","p1"]
assert all(bad[i].region.sign()!=0 for i in (14,16))
print("PASS p1-reflection mutation preserves all increment slots but fails", failed,
      bad[14].region.outward(),bad[16].region.outward())

good = residual(y)
print("independent components",names)
print("endpoint residual remainders", [a.p.as_expr() for a in good])
assert len(good)==18 and all(a.zero() for a in good)
print("PASS direct full endpoint residual 18/18. Distinct inverse identities checked",inverse.cache_info().currsize)

squares = slots(y)
for label,val in zip(("q+alpha","pi+s","phi","p"),squares):
    print("squared slot",label,val.region.outward())
J2=Box(max(s.region.lo for s in squares),max(s.region.hi for s in squares))
low = int(sp.floor(sp.sqrt(J2.lo)*10**6))
assert R(low,10**6)**2 < J2.lo <= J2.hi < R(low+1,10**6)**2
# Since pi>0, B_L^2>k at this L, already larger than J^2.
assert J2.hi < k and L>0 and low==267113
print("PASS k =",k,"L =",L,"floor(10^6 J) =",low,"and J^2",J2.outward(),"< k < B_L^2.")
print("Conclusion restricted to one isolated positive root. No global, uniqueness or continuation inference.")

