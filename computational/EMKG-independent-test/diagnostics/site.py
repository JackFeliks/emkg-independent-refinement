"""Independent physical generators in the x-dependent, z-even sector.

No derivatives of the evolution engine are used. Operators act on the node
index. All three tensor directions are retained. The final axis of the
result is ordered [H, M_x, M_y, M_z, G]. See README.md for the projection.
"""
import numpy as np


def _tensor(a):
    t = np.zeros((len(a), 3, 3))
    t[:, 0, 0], t[:, 1, 1], t[:, 2, 2], t[:, 0, 1] = a.T
    t[:, 1, 0] = t[:, 0, 1]
    return t


def _trace(a):
    return np.einsum("nii->n", a)


def _contract(a, b):
    return np.einsum("nij,nij->n", a, b)


def _gravity(q, pi, Q, v, h, kappa):
    def D(z):
        return (np.roll(z, -1, axis=0) - np.roll(z, 1, axis=0)) / (2*h)

    def R(z):
        return ((np.roll(z, -1, axis=0) - z) + (np.roll(z, 1, axis=0) - z)) / (2*h)

    Y = D(q)
    S = v[:, None, None] * Q
    dS = 0.5 * _trace(Q @ Y)[:, None, None] * S - S @ Y @ Q
    # Gamma[n,k,i,j] = Christoffel^k_ij, with only x differences nonzero.
    gamma = -Q[:, :, 0, None, None] * Y[:, None, :, :]
    gamma[:, :, 0, :] += Q @ Y
    gamma[:, :, :, 0] += Q @ Y
    gamma *= 0.5
    g = np.einsum("nkik->ni", gamma)
    curvature_product = np.einsum("nl,nlij->nij", g, gamma) - np.einsum(
        "nkjl,nlik->nij", gamma, gamma)

    def flux(m):
        return _contract(gamma[:, 0], m) - np.einsum("ni,ni->n", g, m[:, :, 0])

    # Coefficient of lapse after the skew-adjoint first difference.
    curvature = (flux(dS) - _contract(S, curvature_product) - D(flux(S))) / kappa

    # Quadratic gauge-only roughness has been removed. The mixed lapse
    # term becomes a self-adjoint rough difference of its coefficient.
    U = Q @ R(q)
    weight = S[:, 0, 0] / (2*kappa)
    repair = weight * (0.5*_trace(U @ U) - 0.25*_trace(U)**2) - R(weight*_trace(U))
    mix = q @ pi
    kinetic = kappa / v * (_trace(mix @ mix) - 0.5*_trace(mix)**2)

    # In 1D, the term 2*pi^{xj} q_{kj} D_x beta^k is a divergence.
    momentum = -2 * D(mix[:, :, 0])
    momentum[:, 0] += _contract(pi, Y)
    return kinetic + curvature + repair, momentum


def _matter(y, q, Q, v, h, e, mu):
    ax, ay, re, im = y[:, 7:11].T
    ex, ey, pr, ps = y[:, 18:22].T
    phi, p = re + 1j*im, pr + 1j*ps
    H = np.zeros(len(y))
    M = np.zeros((len(y), 3))
    for sign in (-1, 1):
        d = sign * h
        # The incoming x link is stored on the left neighbor. A transverse
        # link has the same value at both ends by translational symmetry.
        A = ax if sign == 1 else np.roll(ax, 1)
        E = ex if sign == 1 else np.roll(ex, 1)
        shifted = np.roll(phi, -sign)
        wx = ((shifted - phi) + np.expm1(1j*e*d*A) * shifted) / d
        wy = np.expm1(1j*e*d*ay) * phi / d
        curl = (np.roll(ay, -sign) - ay) / d
        B = np.sin(e*h*h*curl) / (e*h*h)
        electric = q[:, 0, 0]*E**2 + 2*q[:, 0, 1]*E*ey + q[:, 1, 1]*ey**2
        magnetic = (Q[:, 0, 0]*Q[:, 1, 1] - Q[:, 0, 1]**2)*B**2
        scalar = (Q[:, 0, 0]*abs(wx)**2 + 2*Q[:, 0, 1]*(wx.conj()*wy).real
                  + Q[:, 1, 1]*abs(wy)**2 + mu**2*abs(phi)**2)
        H += 0.25*((electric + abs(p)**2)/v + v*(magnetic + scalar))
        M[:, 0] += 0.5*(ey*B + (p.conj()*wx).real)
        M[:, 1] += 0.5*(-E*B + (p.conj()*wy).real)
    G = (ex - np.roll(ex, 1))/h + e*(ps*re - pr*im)
    return H, M, G


def constraints(y, *, kappa=1.0, e=2.0, mu=1.0, ordinary=False):
    """Return site densities in coordinate volume, no h^3 or sqrt(g) division.

    Input shape (L,22). Per row: qxx qyy qzz qxy N bx by Ax Ay phi1 phi2
    piXX piYY piZZ piXY s rx ry Ex Ey p1 p2. Off-diagonals are true entries.
    The default spatial generator is gauge covariant. ordinary=True subtracts
    the link-Gauss term exactly as in the discrete ordinary shift generator.
    """
    y = np.asarray(y, dtype=np.float64)
    if y.ndim != 2 or y.shape[1] != 22 or len(y) == 0:
        raise ValueError("expected L by 22 field array with positive L")
    if kappa == 0 or e == 0:
        raise ValueError("nonzero kappa and e required")
    if not np.all(np.isfinite(y)):
        raise ValueError("nonfinite phase")
    h = 2*np.pi/len(y)
    q, pi = _tensor(y[:, :4]), _tensor(y[:, 11:15])
    det2 = y[:, 0]*y[:, 1] - y[:, 3]**2
    if np.any((y[:, 0] <= 0) | (det2 <= 0) | (y[:, 2] <= 0)):
        raise ValueError("metric must be positive definite")
    v = np.sqrt(det2*y[:, 2])
    Q = np.linalg.inv(q)
    H, M = _gravity(q, pi, Q, v, h, kappa)
    rho, current, G = _matter(y, q, Q, v, h, e, mu)
    M += current
    if ordinary:
        ax, ay = np.sin(e*h*y[:, 7:9]).T / (e*h)
        M[:, 0] -= 0.5 * (ax + np.roll(ax, 1)) * G
        M[:, 1] -= ay * G
    return np.column_stack((H + rho, M, G))
