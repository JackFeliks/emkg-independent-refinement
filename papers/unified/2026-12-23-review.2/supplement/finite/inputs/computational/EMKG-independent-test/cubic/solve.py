"""Homogeneous covariant-action check. Run with Python 3.9 or later.

This module contains no analytic endpoint or target coefficient. State order:
q_1..q_3, pi_1..pi_3, N, s, phi, p. Units have kappa=3, mu=1/2.
"""
from decimal import Decimal as D, getcontext

KAPPA = D(3)
MASS = D("0.5")
ZERO = D(0)


def initial(u):
    """The prescribed initial family. Use u=0 for the single limiting datum."""
    c = 1 / (1 - u)
    return ((1 - u,) * 3 + (-c * (1 - u / 2) / 3,) * 3
            + (1 - 3 * u / 2, ZERO, 2 * c, u / 2))


def rates(z, alpha=1):
    """Legendre inversion and Euler–Lagrange momentum rates at fixed velocities.

    alpha=1 gives harmonic slicing. alpha=-1 is a deliberate sign change.
    """
    q, pi = z[:3], z[3:6]
    N, s, phi, p = z[6:]
    if N <= 0 or min(q) <= 0:
        raise ArithmeticError("Lost positive lapse or spatial metric")
    volume = (q[0] * q[1] * q[2]).sqrt()
    b = tuple(KAPPA * (v * m + alpha * N * s / 2) / volume
              for v, m in zip(q, pi))
    expansion = -sum(b) / 2
    H = tuple(x + expansion for x in b)
    dq = tuple(2 * N * v * h for v, h in zip(q, H))
    gauge = KAPPA * N**3 * s / volume
    dN = alpha * N**2 * expansion + gauge
    dphi = N * p / volume
    gravity = N * volume * (sum(h*h for h in H) - expansion**2) / KAPPA
    driver = volume * gauge**2 / (2 * KAPPA * N**3)
    kinetic = volume * dphi**2 / (2 * N)
    potential = N * volume * (MASS * phi)**2 / 2
    lagrangian = gravity + driver + kinetic - potential
    dpi = tuple(lagrangian / (2 * v) - 2 * N * m * h
                for v, m, h in zip(q, pi, H))
    ds = -(gravity + 3*driver + kinetic + potential) / N - alpha*s*N*expansion
    dp = -N * volume * MASS**2 * phi
    return dq + dpi + (dN, ds, dphi, dp)


def density(z, use_velocity=False):
    """Gauss–Codazzi with ADM momentum or the unprojected expansion rates."""
    q, pi = z[:3], z[3:6]
    N, s, phi, p = z[6:]
    volume = (q[0] * q[1] * q[2]).sqrt()
    if use_velocity:
        K = [v / (2*N*d) for v, d in zip(rates(z)[:3], q)]
    else:
        trace = sum(d*m for d, m in zip(q, pi))
        K = [KAPPA * (d*m - trace/2) / volume for d, m in zip(q, pi)]
    ricci_normal = sum(K)**2 - sum(v*v for v in K)
    rho = ((p / volume)**2 + (MASS * phi)**2) / 2
    return volume * (rho - ricci_normal / KAPPA)


def residual(x, y, k, alpha=1):
    stage = tuple((xi + yi) / 2 for xi, yi in zip(x, y))
    return tuple(yi - xi - k * fi for xi, yi, fi in zip(x, y, rates(stage, alpha)))


def norm_inf(v):
    return max(abs(a) for a in v)


def solve_linear(A, b):
    """Dense partial pivoting for the ten-dimensional Newton system."""
    n = len(b)
    rows = [list(row) + [rhs] for row, rhs in zip(A, b)]
    for i in range(n):
        best = max(range(i, n), key=lambda r: abs(rows[r][i]))
        rows[i], rows[best] = rows[best], rows[i]
        p = rows[i][i]
        if not p:
            raise ArithmeticError("Singular stage Jacobian")
        for r in range(i + 1, n):
            factor = rows[r][i] / p
            for j in range(i+1, n+1):
                rows[r][j] -= factor * rows[i][j]
    out = [ZERO] * n
    for i in reversed(range(n)):
        out[i] = (rows[i][-1] - sum(rows[i][j] * out[j] for j in range(i+1, n))) / rows[i][i]
    return tuple(out)


def step(x, k, tol, alpha=1):
    """Solve y−x−k f((x+y)/2)=0. Only the initial state seeds Newton."""
    y = tuple(x)
    n = len(y)
    delta = D(10) ** -(getcontext().prec // 3)
    for it in range(16):
        r = residual(x, y, k, alpha)
        err = norm_inf(r)
        if err <= tol:
            return y, err, it
        columns = []
        for j in range(n):
            d = delta * max(1, abs(y[j]))
            up, down = list(y), list(y)
            up[j] += d
            down[j] -= d
            plus, minus = residual(x, up, k, alpha), residual(x, down, k, alpha)
            columns.append(tuple((a-b)/(2*d) for a, b in zip(plus, minus)))
        correction = solve_linear(zip(*columns), r)
        y = tuple(v - change for v, change in zip(y, correction))
    raise ArithmeticError("Failed to converge")
