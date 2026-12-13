"""Geometric EMKG reference on the invariant magnetic sector, periodic in x.

Uses positive K = Lie_n q / 2, G_ab = κ T_ab / 2 and A_t = 0.
State contains all three spatial axes. No Hamiltonian differentiation,
midpoint steps, evolution stencil, or projection of numerical residuals.
"""

from __future__ import annotations

import numpy as np

KAPPA = 1.
E_CHARGE = 2.
MASS = 1.
I = np.eye(3)
X = I[0]
XX = np.outer(X, X)
ein = np.einsum
COLUMNS = ("qxx qyy qzz qxy N betaX betaY Ax Ay phi1 phi2 "
           "piXX piYY piZZ piXY s rx ry Ex Ey p1 p2").split()


def J(a):
    return np.stack([-a[..., 1], a[..., 0]], axis=-1)


def tr(a):
    return a.trace(axis1=-2, axis2=-1)


def sym(a):
    return 0.5 * (a + a.swapaxes(-1, -2))


def col(a):
    return a[:, None]


def mat(a):
    return a[:, None, None]


def vecmat(a, b):
    return ein("nij,nj->ni", a, b)


def pack(q, K, lapse, beta, A, E, phi, p):
    n = len(lapse)
    return np.column_stack((q.reshape(n, 9), K.reshape(n, 9),
                            lapse, beta, A, E, phi, p))


def unpack(y):
    return (y[:, :9].reshape(-1, 3, 3), y[:, 9:18].reshape(-1, 3, 3),
            y[:, 18], y[:, 19:22], y[:, 22:25], y[:, 25:28],
            y[:, 28:30], y[:, 30:32])


def coords(n):
    return 2 * np.pi * np.arange(n) / n


def magnetic(n):
    # The Gauss equation fixes p_im. The y momentum equation gives
    # K_xy = -κ E^x A_y / 2 for the chosen integration constant.
    x = coords(n)
    B = 1 + np.sin(x)
    dB = np.cos(x)
    phi, p = np.zeros((2, n, 2))
    E, A, beta = np.zeros((3, n, 3))
    phi[:, 0] = p[:, 0] = 1.
    E[:, 0] = A[:, 1] = B
    p[:, 1] = -dB / E_CHARGE
    lapse = np.ones(n)
    q = np.tile(I, (n, 1, 1))
    K = np.zeros_like(q)
    K[:, 1, 1] = K[:, 2, 2] = -.5
    shear = -.5 * KAPPA * B**2
    K[:, 0, 1] = K[:, 1, 0] = shear
    # Solve R + (tr K)^2 - K:K = κ ρ with R=0, K_yy=K_zz=-1/2.
    rho = (B**2 + dB**2 + (p**2).sum(1) + (E_CHARGE * B)**2 + MASS**2) / 2
    K[:, 0, 0] = .25 - .5 * KAPPA * rho - shear**2
    return pack(q, K, lapse, beta, A, E, phi, p)


def metric(q):
    # Full 3x3 construction explicitly uses dot and cross products.
    a, b, c = q[:, 0], q[:, 1], q[:, 2]
    abc = np.stack((np.cross(b, c), np.cross(c, a), np.cross(a, b)), axis=2)
    det = (a * abc[:, :, 0]).sum(1)
    if np.min(det) <= 0:
        raise ValueError("nonpositive determinant")
    return abc / mat(det), np.sqrt(det)


def canonical(y, tangent=None):
    """Vertex samples of the canonical fields or of their time derivative."""
    q, K, lapse, beta, A, E, phi, p = unpack(y)
    Q, v = metric(q)
    shape = Q @ K
    pi = mat(v/KAPPA) * ((shape - mat(tr(shape))*I) @ Q)
    if tangent is not None:
        q, Kdot, lapse, beta, A, E, phi, p = unpack(tangent)
        # q now denotes qdot.
        dQ = -Q @ q @ Q
        dshape = dQ @ unpack(y)[1] + Q @ Kdot
        pi = (.5*mat(tr(Q @ q))*pi +
              mat(v/KAPPA)*((dshape-mat(tr(dshape))*I) @ Q +
                            (shape-mat(tr(shape))*I) @ dQ))
    ix = ([0, 1, 2, 0], [0, 1, 2, 1])
    return np.column_stack((q[:, ix[0], ix[1]], lapse, beta[:, :2], A[:, :2],
                            phi, pi[:, ix[0], ix[1]], np.zeros((len(y), 3)),
                            E[:, :2], p))


class Reference:
    def __init__(self, n):
        self.n = n
        self.k = 1j * np.fft.rfftfreq(n, d=1/n)
        if n % 2 == 0:
            self.k[-1] = 0  # odd derivative at the real Nyquist frequency

    def dx(self, a):
        hat = np.fft.rfft(a, axis=0)
        hat *= self.k.reshape((-1,) + (1,) * (a.ndim-1))
        return np.fft.irfft(hat, n=self.n, axis=0)

    def evaluate(self, y, monitor=False):
        dx = self.dx
        q, K, N, b, A, E, phi, p = unpack(y)
        dq, dK, dN, db, dA, _, dphi, _ = unpack(dx(y))
        Q, v = metric(q)
        if np.min(N) <= 0:
            raise ValueError("nonpositive lapse")
        S = Q @ K
        mean = tr(S)

        # Spatial Levi-Civita connection and three-dimensional Ricci tensor.
        # Only coordinate 0 carries derivatives. All contractions run 0..2.
        L = X[None, :, None, None] * dq[:, None, :, :]
        gamma = 0.5 * ein("nkl,nlij->nkij", Q,
                           L.swapaxes(1, 2) + L.transpose(0, 2, 3, 1) - L)
        trace_gamma = ein("nkkj->nj", gamma)
        Ric = sym(dx(gamma[:, 0]) - dx(trace_gamma)[:, :, None]*X
                  + ein("nijl,nl->nij", gamma.transpose(0, 2, 3, 1), trace_gamma)
                  - ein("nkjl,nlik->nij", gamma, gamma))

        # Matter from the normal / tangential split.
        F = X[None, :, None]*dA[:, None, :] - dA[:, :, None]*X
        Fup = Q @ F @ Q
        W = X[None, :, None]*dphi[:, None, :] + E_CHARGE*A[:, :, None]*J(phi)[:, None, :]
        V = Q @ W
        electric = vecmat(q, E) / col(v)
        electric2 = (electric * E).sum(1) / v
        F2 = (Fup * F).sum((1, 2))
        m2 = MASS**2 * (phi**2).sum(1)

        if monitor:
            rho = .5 * (electric2 + .5*F2 + (p**2).sum(1)/v**2 +
                        (V*W).sum((1, 2)) + m2)
            # H is the canonical scalar density with sign and volume.
            geom = tr(Q @ Ric) + mean**2 - tr(S @ S)
            H = v * (rho - geom/KAPPA)
            divK = (dx(S[:, 0]) + ein("nj,nji->ni", trace_gamma, S)
                    - ein("nkji,njk->ni", gamma, S))
            M = (vecmat(F, E) + vecmat(W, p) -
                 col(2*v/KAPPA) * (divK - col(dx(mean))*X))
            G = dx(E[:, 0]) + E_CHARGE * (p*J(phi)).sum(1)
            return H, M, G, rho

        # Einstein evolution with sign K=+Lie_n q/2. Stress is the
        # trace-reversed spatial stress, including electromagnetic trace zero.
        source = (F @ Q @ F.swapaxes(1, 2) - electric[:, :, None]*electric[:, None, :]
                  + mat(.5*electric2 - .25*F2 + .5*m2)*q + W @ W.swapaxes(1, 2))
        Hess = mat(dx(dN))*XX - mat(dN)*gamma[:, 0]

        def lie(t, dt):
            return mat(b[:, 0])*dt + 2*sym(vecmat(t, db)[:, :, None]*X)

        qdot = lie(q, dq) + mat(2*N)*K
        Kdot = lie(K, dK) + Hess + mat(N)*(-Ric - mat(mean)*K +
                                           2*sym(K @ S) + .5*KAPPA*sym(source))
        Ndot = b[:, 0]*dN + N**2*mean
        bdot = (col(b[:, 0])*db + col(N**2)*ein("nij,nkij->nk", Q, gamma)
                - col(N*dN)*Q[:, :, 0])

        # Scalar and Maxwell equations in charge-covariant divergence form.
        flux = mat(N*v)*V + b[:, :, None]*p[:, None, :]
        phidot = col(N/v)*p + ein("ni,nij->nj", b, W)
        pdot = dx(flux[:, 0]) + E_CHARGE*ein("ni,nij->nj", A, J(flux)) - col(N*v*MASS**2)*phi
        Adot = col(N)*electric + ein("ni,nij->nj", b, F)
        mflux = col(N*v)*Fup[:, 0] + col(b[:, 0])*E - col(E[:, 0])*b
        Edot = dx(mflux) - E_CHARGE*vecmat(flux, J(phi))
        return pack(qdot, Kdot, Ndot, bdot, Adot, Edot, phidot, pdot)

    def advance(self, y, dt):
        f = self.evaluate
        k1 = f(y)
        k2 = f(y + .5*dt*k1)
        k3 = f(y + .5*dt*k2)
        k4 = f(y + dt*k3)
        return y + dt/6*(k1 + 2*k2 + 2*k3 + k4)
