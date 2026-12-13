"""Certify two positive remote solutions by exact one-dimensional sign checks.

The only project dependency used for the proof is continuation.Box and its
Fraction arithmetic. No Newton step, floating-point operation, or stored CSV
is used. The centers below were chosen from the numerical exploration.
"""
from fractions import Fraction as Q

from continuation import Box


def polynomials(x, B):
    """Return F*x^2*S, the squared second equation, its sign guard and f_x."""
    p = x - Q(3, 16)
    S = 1 + x**2 / 4
    H = p**2 + 2*p*x/3 - x*(2*p+x)*B - x**2*B**2/4
    f = H*S + x**4
    a = (p**2/2 + 2*p*x/3 - 3*p*x*B/4)*S**2 + x**4*(x**2/4 - Q(1, 2))
    g = a**2 - x**6*S**4*(1-B)
    Hx = 2*p + 2*(p+x)/3 - (2*p+4*x)*B - x*B**2/2
    fx = Hx*S + H*x/2 + 4*x*x**2
    return f, g, a, fx


def sign(interval):
    if interval.lo > 0:
        return 1
    if interval.hi < 0:
        return -1
    raise ArithmeticError("Sign unresolved")


def horizontal_sign(X, fixed_B):
    """Check all closed subintervals on a horizontal side, including endpoints."""
    cuts = [X.lo + (X.hi-X.lo)*j/32 for j in range(33)]
    signs = {sign(polynomials(Box(l, r), Box(fixed_B))[1])
             for l, r in zip(cuts, cuts[1:])}
    if len(signs) != 1:
        raise ArithmeticError("Mixed signs on horizontal side")
    return signs.pop()


def certify(cx, cB, mx, mB):
    h = Q(1, 10**8)
    X = Box(Q(cx)-mx*h, Q(cx)+mx*h)
    Y = Box(Q(cB)-mB*h, Q(cB)+mB*h)
    if not (X.lo > Q(3, 32) and -1 < Y.lo < Y.hi < 1):
        raise ArithmeticError("Outside positive stage and endpoint domain")
    _, _, a, fx = polynomials(X, Y)
    if sign(a) != 1:
        raise ArithmeticError("Squaring could produce a false root")
    dx = sign(fx)
    left, right = [sign(polynomials(Box(v), Y)[0]) for v in (X.lo, X.hi)]
    bottom, top = [horizontal_sign(X, v) for v in (Y.lo, Y.hi)]
    if left != -dx or right != dx or bottom != -top:
        raise ArithmeticError("Missing opposite signs")
    print(f"Center (x,B) = ({cx}, {cB}), radii ({mx}, {mB}) times 10^-8")
    print(f"Signs a {sign(a):+d}, df/dx {dx:+d}, f left/right {left:+d}/{right:+d}, "
          f"g bottom/top {bottom:+d}/{top:+d}")
    return X


def run():
    print("""Two distinct positive isotropic midpoint roots at k=3/8 for the fixed datum
Reproduce with python3 -B existence.py from the cubic directory.

The paper reduction in continuation.txt uses x=3N/16, B=1-1/q at the
stage, d=1-3/(16x), S=1+x^2/4. Its two equations are F=G=0. Put
 f=x^2 S F,  a=x^2 S^2 (G+x sqrt(1-B)),  g=a^2-x^6 S^4 (1-B).
On each closed rectangle x>3/32 and -1<B<1 guarantee positive stage
and endpoint metrics and lapses. The check a>0 makes g=0 equivalent
to G=0. The sign of df/dx is computed at fixed B, with d substituted.

For each fixed B the left and right signs and strict x monotonicity
give exactly one interior zero x(B) of f. This function is continuous
by the implicit function theorem. The bottom and top signs of g are
opposite, so g(x(B),B) has at least one zero by the intermediate value
theorem. The reconstruction in continuation.txt gives a midpoint root.

All tests use rational interval arithmetic from continuation.Box.
Each horizontal side is covered by 32 equal closed intervals. Both
vertical sides, the derivative and a use their full respective domains.
The numerical centers serve only to select the rectangles.
""")
    low = certify("0.117083012254", "0.655316364514", 1, 20)
    high = certify("1.480326670851", "0.926906743740", 3, 1)
    if not low.hi < Q(1, 8) < 1 < high.lo:
        raise ArithmeticError("Rectangles too close to the excluded band")
    print("""
PASS  At least one root in each rectangle. The x intervals are disjoint
and lie outside [1/8,1], the excluded stage band at this k. Existence
here does not show global root counts or continuation from k=0. These
are exact arithmetic checks plus a paper argument, without Lean verification.""")


if __name__ == "__main__":
    run()
