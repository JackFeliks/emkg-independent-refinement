"""Follow the fixed-data curve and check an exclusion rectangle over Q."""
from fractions import Fraction as Q
from decimal import Decimal as D, localcontext
from solve import initial, residual, norm_inf, ZERO


class Box:
    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = Q(hi) if hi is not None else self.lo
        if self.lo > self.hi:
            raise ValueError("Reversed interval")

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, other):
        y = box(other)
        return Box(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        y = box(other)
        data = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
        return Box(min(data), max(data))

    __rmul__ = __mul__

    def __pow__(self, n):
        if n <= 0 or n % 2:
            raise ValueError("Only positive even powers")
        a, b = self.lo**n, self.hi**n
        return Box(min(a,b) if self.excludes_zero() else 0, max(a,b))

    def __truediv__(self, n):
        return self * Q(1,n)

    def excludes_zero(self):
        return self.lo > 0 or self.hi < 0

    def bisect(self):
        m = (self.lo+self.hi)/2
        return Box(self.lo,m), Box(m,self.hi)


def box(y):
    return y if isinstance(y,Box) else Box(y)


def exclude(xlo,xhi,N=None):
    # Clear r^2*S and r^2*S^2 respectively. r>0 and S>0 on each box.
    pending = [(Box(xlo,xhi), Box(-1,1), 0)]
    counts = [0,0,0]
    depth = 0
    while pending:
        x,B,i = pending.pop()
        depth = max(depth,i)
        r = x if N is None else Box(1)
        p = x-Q(3,16) if N is None else Box(1-1/N)
        S = 1+x**2/4
        f = (p**2+2*p*r/3-r*(2*p+r)*B-r**2*B**2/4)*S+r**2*x**2
        if f.excludes_zero():
            counts[0] += 1
            continue
        a = (p**2/2+2*p*r/3-3*p*r*B/4)*S**2+r**2*x**2*(x**2/4-Q(1,2))
        if a.hi < 0:
            counts[1] += 1
            continue
        if (a**2-r**4*x**2*S**4*(1-B)).excludes_zero():
            counts[2] += 1
            continue
        if i >= 22:
            raise ArithmeticError(("Unresolved box",float(x.lo),float(B.lo)))
        pending.extend((y,C,i+1) for y in x.bisect() for C in B.bisect())
    return counts,depth


def follow(x, seed):
    d,B = seed
    S = 1+x*x/4
    for _ in range(25):
        w = (1-B).sqrt()
        f = d*d+2*d/3-(2*d+1)*B-B*B/4+x*x/S
        g = d*d/2+2*d/3-3*d*B/4+x*x*(x*x/4-D("0.5"))/(S*S)-x*w
        if max(abs(f),abs(g)) < D("1e-57"):
            break
        a,b = 2*d+D(2)/3-2*B, -(2*d+1)-B/2
        c,h = d+D(2)/3-3*B/4, -3*d/4+x/(2*w)
        det = a*h-b*c
        d,B = d+(b*g-h*f)/det, B+(c*f-a*g)/det
    else:
        raise ArithmeticError("Newton failed")
    k = 2*x*(1-d)
    N,q = 1/(1-d),1/(1-B)
    z = initial(ZERO)
    y = reconstruct(x,(d,B))
    r = norm_inf(residual(z,y,k))
    if r > D("1e-47") or min(*y[:3],y[6],k) <= 0:
        raise ArithmeticError(("Bad reconstruction",x,k,q,N,r))
    return k,(d,B),q,N,r


def reconstruct(x, seed):
    d,B = seed
    S = 1+x*x/4
    N,q = 1/(1-d),1/(1-B)
    V = q*q.sqrt()
    A = d-3*B/2
    P = -q.sqrt()*(B+A/2)/x
    s = V*A/(3*N*x)
    phi = 2/S
    stage = (q,)*3+(P/3,)*3+(N,s,phi,-x*V*phi/4)
    z = initial(ZERO)
    y = tuple(2*m-u for m,u in zip(stage,z))
    return y


def show(x, result):
    k,_,q,N,r = result
    print(f"{x:.14f} {k:.14f} {q:.14f} {N:.14f} {r:.4E}")


def run():
    print("""Fixed initial datum. Follow-up to the failed Newton trial at k=3/8.
Reproduce with python3 -B continuation.py from the cubic directory.
The small-step positive diagonal branch cannot be continued as a continuous
function of increasing k all the way to 3/8. This statement combines a
paper reduction with exhaustive rational interval checks. No Lean proof.
The fold location and the two distant solutions below are numerical.

Reduction
Let z=(1,1,1,-1/3,-1/3,-1/3,1,0,2,0), t=k/2, m=z+t f(m), Y=2m-z.
All variables below refer to m. Use the ten rates in solve.py and README.md.
On an isotropic stage set q_i=q, P=sum pi_i, V=q^(3/2), x=t N,
B=1-1/q, d=1-1/N, A=d-3B/2, S=1+x^2/4. The metric, lapse and scalar
equations give H_i=B/(2x), P=-sqrt(q)(B+A/2)/x, s=V A/(3Nx),
phi=2/S, p=-x V phi/4. The s and summed pi equations reduce to
 F=d^2+2d/3-(2d+1)B-B^2/4+x^2/S=0,
 G=d^2/2+2d/3-3dB/4+x^2(x^2/4-1/2)/S^2-x sqrt(1-B)=0.
The reconstruction check uses all ten original equations.

Why a positive diagonal graph from k=0 stays isotropic
The local midpoint root is unique by the implicit function theorem and
symmetric by permutation invariance. Its initial stage slopes in q_i,N
are 1/2,3/4. Along this local branch q>1,N>1 for small k>0. A first
return to N=1 is impossible by G<0 when d=0 and 0<x<=3/16. A first
return to q=1 is impossible by F>0 when B=0 and d>=0.

To exclude departure from isotropy, put B_i=1-1/q_i, W=sum B_i,
M_i=q_i pi_i. Even off isotropy the velocity equations imply
 M_i=V(B_i-d-W/2)/(6x),  V=sqrt(q_1 q_2 q_3).
The momentum equations imply M_i(1+B_i)+q_i/3=t L/2 for all i.
Subtracting the i,j equations gives
 (B_i-B_j)(1-d-W/2+B_i+B_j+2x q_i q_j/V)=0.
At isotropy with q>=1 that second factor is 1/N+B/2+2x sqrt(q)>0.
By continuity it stays positive nearby. Equality of all B_i then forces
equality of all pi_i. These first-exit arguments give isotropy and q,N>1
throughout any continuous positive diagonal graph starting at k=0.

Exact interval exclusion
Test -1<=B<=1 (positive endpoint implies -1<B<1). For fixed k=3/8
use r=x, p0=x-3/16. For fixed N use r=1, p0=1-1/N. Then d=p0/r.
On each closed subrectangle in (x,B), bound F r^2 S and
 a=(G+x sqrt(1-B)) r^2 S^2
as polynomials using exact rational interval arithmetic. Reject if
0 is outside the first bound, a<0, or 0 is outside the bound for
a^2-r^4 x^2 S^4(1-B). Otherwise bisect both coordinates and repeat.
Any unresolved box raises an error. Counts below are rejected leaves
in the three respective tests, followed by maximum subdivision depth.""")
    for label,lo,hi,N in [
            ("N=2, 0<=k<=3/10",0,Q(3,10),Q(2)),
            ("N=16/3, 3/10<=k<=3/8",Q(4,5),1,Q(16,3)),
            ("k=3/8, 2/3<=N<=16/3",Q(1,8),1,None)]:
        counts,depth = exclude(lo,hi,N)
        print(f"{label}  x in [{lo},{hi}]  PASS  {counts}  depth {depth}")
    print("""
Thus N starts below 2 and remains below 2 through k=3/10. It remains
below 16/3 thereafter. At k=3/8 the entire possible range 1<N<16/3
is excluded. This does not exclude other roots, discontinuous choices,
nonmonotone paths in k or evolution outside the tested diagonal system.

Numerical continuation
Carry d,B from the preceding x, starting at (0,0), solve F=G=0 at
76 decimal digits and reconstruct k=2x(1-d). Residual is ||Y-z-k f(m)||inf.
Columns are x, k, stage q, stage N, residual.""")
    seed = (ZERO,ZERO)
    rows = []
    for i in range(1,801):
        x=D(i)/1000
        row=follow(x,seed)
        seed=row[1]
        rows.append((x,row))
        if i in (1,100,200,300,340,350,360,370,380,400,500,600,700,800):
            show(x,row)
    print(f"Maximum residual across all 800 samples {max(v[4] for _,v in rows):.5E}")
    x,row = max(rows,key=lambda pair:pair[1][0])
    seed=row[1]
    lo,hi=x-D(".001"),x+D(".001")
    for _ in range(95):
        l,r=(2*lo+hi)/3,(lo+2*hi)/3
        if follow(l,seed)[0] < follow(r,seed)[0]:
            lo=l
        else:
            hi=r
    x=(lo+hi)/2
    row=follow(x,seed)
    print("Estimated local maximum by ternary search around the sampled peak")
    show(x,row)
    h=D("1e-4")
    curvature=(follow(x+h,seed)[0]+follow(x-h,seed)[0]-2*row[0])/h**2
    print(f"Second difference divided by h^2 at h=1e-4 is {curvature:.9f}.")
    print("""
Remote numerical roots at k=3/8
Use bisection in x with independent Newton seeds (d,B) near
(-0.6,0.65) and (0.87,0.927), on [0.116,0.118] and [1.47,1.49].
The residual is recomputed at exactly k=3/8.""")
    for start,end,a,b in [(".116",".118","-.6",".65"),("1.47","1.49",".87",".927")]:
        lo,hi,seed=D(start),D(end),(D(a),D(b))
        target=D(3)/8
        if not follow(lo,seed)[0]<target<follow(hi,seed)[0]:
            raise ArithmeticError("Lost bracket")
        for _ in range(193):
            x=(lo+hi)/2
            k,seed,q,N,r=follow(x,seed)
            if k < target:
                lo=x
            else:
                hi=x
        exact_r=norm_inf(residual(initial(ZERO),reconstruct(x,seed),target))
        if exact_r > D("1e-49"):
            raise ArithmeticError("Bad remote root")
        show(x,(target,seed,q,N,exact_r))
    print("PASS  Numerical checks and exact interval exclusion complete.")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec=76
        run()
