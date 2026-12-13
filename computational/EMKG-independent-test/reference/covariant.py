"""Independent residuals formed from the evolved metric and potentials alone.

Checks the coordinate Einstein, Maxwell, charged KG and harmonic gauge
equations by differentiating nine output slices at one interior time.
No K, E, p, geometric evolution RHS or projected identities enter.
"""

import numpy as np


def residuals(samples, stride, kappa=1., charge=2., mass=1.):
    # Input maps signed time offsets -4..4 to arrays with canonical columns.
    def primitives(y):
        x, y_, z, xy, lapse, bx, by, ax, ay, u, v = y[:, :11].T
        g = np.zeros((len(y), 4, 4))
        g[:, 1, 1], g[:, 2, 2], g[:, 3, 3] = x, y_, z
        g[:, 1, 2] = g[:, 2, 1] = xy
        g[:, 0, 1] = g[:, 1, 0] = x*bx + xy*by
        g[:, 0, 2] = g[:, 2, 0] = xy*bx + y_*by
        g[:, 0, 0] = -lapse**2 + bx*g[:, 0, 1] + by*g[:, 0, 2]
        A = np.zeros((len(y), 4))
        A[:, 1], A[:, 2] = ax, ay
        return g, A, u+1j*v

    fields = {r: primitives(samples[r]) for r in range(-4, 5)}
    n = len(samples[0])
    mode = np.fft.fftfreq(n, 1/n)
    if n % 2 == 0:
        mode[n//2] = 0

    def derivative(f, i, r=0):
        obj = f(r)
        if i == 0:
            return ((f(r-2)-f(r+2)) + 8*(f(r+1)-f(r-1))) / (12*stride)
        if i == 1:
            hat = np.fft.fft(obj, axis=0)
            hat *= (1j*mode).reshape((-1,) + (1,) * (obj.ndim-1))
            result = np.fft.ifft(hat, axis=0)
            return result if np.iscomplexobj(obj) else result.real
        return np.zeros_like(obj)

    axes = range(4)
    gamma, mag, current = {}, {}, {}
    for r in range(-2, 3):
        g, A, phi = fields[r]
        detroot = np.sqrt(-np.linalg.det(g))
        inv = np.linalg.inv(g)
        dg = np.stack([derivative(lambda t: fields[t][0], i, r) for i in axes], axis=1)
        G = np.empty_like(dg)
        for i in axes:
            for j in axes:
                G[:, :, i, j] = np.einsum("nab,nb->na", inv, (
                    dg[:, i, j, :]+dg[:, j, i, :]-dg[:, :, i, j]))*.5
        gamma[r] = G
        dA = np.stack([derivative(lambda t: fields[t][1], i, r) for i in axes], axis=1)
        F = dA-dA.swapaxes(-1, -2)
        W = np.stack([derivative(lambda t: fields[t][2], i, r) +
                      1j*charge*A[:, i]*phi for i in axes], axis=1)
        mag[r] = detroot[:, None, None] * (inv @ F @ inv)
        current[r] = detroot[:, None]*np.einsum("nab,nb->na", inv, W)
        if r == 0:
            T = ((W[:, :, None].conj()*W[:, None, :]).real
                 + F @ inv @ F.swapaxes(-1, -2))
            F2 = np.sum(mag[r]*F, axis=(1, 2)) / detroot
            scalar2 = np.sum(W.conj()*current[r], axis=1).real / detroot
            T -= g*(.25*F2+.5*(scalar2+mass**2*abs(phi)**2))[:, None, None]

    g, A, phi = fields[0]
    detroot = np.sqrt(-np.linalg.det(g))
    inv = np.linalg.inv(g)
    Ga = gamma[0]
    dGa = [derivative(lambda t: gamma[t], i) for i in axes]
    Ric = np.zeros_like(g)
    for i in axes:
        for j in axes:
            for k in axes:
                Ric[:, i, j] += dGa[k][:, k, i, j] - dGa[j][:, k, i, k]
                for a in axes:
                    Ric[:, i, j] += (Ga[:, k, k, a]*Ga[:, a, i, j] -
                                     Ga[:, k, j, a]*Ga[:, a, i, k])
    R = np.sum(inv * Ric, axis=(1, 2))
    G = Ric - .5*g*R[:, None, None]
    div_F = sum(derivative(lambda t: mag[t][:, i], i) for i in axes)
    src = charge * (phi[:, None].conj()*current[0]).imag
    div_W = sum(derivative(lambda t: current[t][:, i], i) +
                1j*charge*A[:, i]*current[0][:, i] for i in axes)
    harmonic = np.einsum("nij,naij->na", inv, Ga)
    norms = {
        "Einstein": G - (.5*kappa)*T,
        "Maxwell": (div_F-src)/detroot[:, None],
        "KG": div_W/detroot - mass**2*phi,
        "harmonic": harmonic,
        "reversed_stress": G + (.5*kappa)*T,
        "reversed_current": (div_F+src)/detroot[:, None],
    }
    return {name: float(np.max(np.abs(v))) for name, v in norms.items()}
