"""Cross-check site.py by direct summation with test lapse and shift.

Run from EMKG-independent-test using python3 -B -m diagnostics.check.
All cases are deterministic and require only NumPy.
"""
from itertools import product
import math
import numpy as np
from .site import constraints

axes = range(3)


def tensor(a):
    x, y, z, xy = a
    return np.array([[x, xy, 0.], [xy, y, 0.], [0., 0., z]])


def direct_frame(y, lapse, shift, *, remove=True):
    """Evaluate the summed physical generator before summation by parts.

    Direct index formulas with κ=μ=1 and e=2, positive lapse, 3D shift.
    All sums refer to a single transverse cell.
    """
    h = 2*np.pi/len(y)
    e = 2.
    values = []
    for j in range(len(y)):
        jm, jp = j-1, (j+1) % len(y)
        n, b = lapse[j], shift[j]
        q, pi = tensor(y[j, :4]), tensor(y[j, 11:15])
        v, Q = math.sqrt(np.linalg.det(q)), np.linalg.inv(q)
        d = np.zeros((3, 3, 3))
        d[0] = tensor((y[jp, :4] - y[jm, :4])/(2*h))
        dn, db = np.zeros(3), np.zeros((3, 3))
        dn[0] = (lapse[jp]-lapse[jm])/(2*h)
        db[0] = (shift[jp]-shift[jm])/(2*h)
        g = np.zeros_like(d)
        L = np.zeros_like(d)
        for k, i, r in product(axes, repeat=3):
            g[k, i, r] = 0.5*sum(Q[k, a]*(d[i, r, a]+d[r, i, a]-d[a, i, r]) for a in axes)
            L[k, i, r] = v*(dn[k]*Q[i, r] + n*sum(
                (0.5*Q[a, t]*Q[i, r] - Q[i, a]*Q[t, r])*d[k, a, t]
                for a, t in product(axes, repeat=2)))
        curvature = sum(
            g[k, i, r]*L[k, i, r] - g[k, i, k]*L[r, i, r] - n*v*Q[i, r]*sum(
                g[k, k, t]*g[t, i, r] - g[k, r, t]*g[t, i, k] for t in axes)
            for i, r, k in product(axes, repeat=3))
        kinetic = n/v*(np.sum(pi * (q @ pi @ q)) - 0.5*np.sum(q*pi)**2)
        transport = sum(pi[i, r]*(b[k]*d[k, i, r] + q[k, r]*db[i, k] + q[i, k]*db[r, k])
                        for i, r, k in product(axes, repeat=3))
        Z = tensor((y[jp, :4]+y[jm, :4]-2*y[j, :4])/(2*h))
        zn = (lapse[jp]+lapse[jm]-2*n)/(2*h)
        zb = (shift[jp]+shift[jm]-2*b)/(2*h)
        U = Q @ Z
        gauge = v*Q[0, 0]/(2*n)*(zn**2 - zb @ q @ zb)
        repair = v*Q[0, 0]/2*(n*(0.5*np.trace(U @ U) - 0.25*np.trace(U)**2)
                            - np.trace(U)*zn) + gauge

        matter = 0.
        phi, p = y[j, 9:11], y[j, 20:22]
        for sign in (-1, 1):
            step = h*sign
            j2 = jm if sign < 0 else jp
            link = jm if sign < 0 else j
            A = [y[link, 7], y[j, 8], 0.]
            E = np.array([y[link, 18], y[j, 19], 0.])
            W = np.zeros((3, 2))
            B = np.zeros((3, 3))
            for i in axes:
                angle = e*step*A[i]
                c, s = math.cos(angle), math.sin(angle)
                u = y[j2, 9:11] if i == 0 else phi
                W[i] = (np.array([[c, -s], [s, c]]) @ u - phi)/step
            B[0, 1] = math.sin(e*step*(y[j2, 8]-y[j, 8]))/(e*step**2)
            B[1, 0] = -B[0, 1]
            matter += 0.5*(n*((E @ q @ E + p @ p)/(2*v)
                               + v/4*np.sum((Q @ B @ Q)*B)
                               + v/2*(np.sum(Q*(W @ W.T)) + phi @ phi))
                           + b @ (B @ E + W @ p))
        values.append(kinetic + transport + curvature + repair + matter - (gauge if remove else 0.))
    return math.fsum(values)


def random_frame_test():
    rng = np.random.default_rng(8642)
    L = 13
    y = rng.normal(size=(L, 22))
    y[:, :4] = y[:, :4]*0.1 + [1.1, 0.96, 1.2, 0.1]
    y[:, 4] = 1.+rng.random(L)
    sites = constraints(y)
    zero, one = np.zeros((L, 3)), np.ones(L)
    base = direct_frame(y, one, zero)
    # Unit spike tests at each site, including the transverse and z shifts.
    spikes = np.zeros_like(sites[:, :4])
    for j in range(L):
        a = np.eye(L)[j]
        spikes[j, 0] = direct_frame(y, one+2*a, zero) - direct_frame(y, one+a, zero)
        for i in axes:
            b = zero.copy()
            b[j, i] = 1
            spikes[j, i+1] = direct_frame(y, one, b) - base
    spike_error = np.max(abs(spikes - sites[:, :4]))
    assert spike_error < 2e-11
    # Compare arbitrary nonlinear test frames, with a sign-changing lapse
    # test represented by the difference of two positive lapse frames.
    a, b = rng.normal(size=L), rng.normal(size=(L, 3))
    lhs = direct_frame(y, 1+a*a+a, b) - direct_frame(y, 1+a*a, zero)
    rhs = a @ sites[:, 0] + np.sum(b*sites[:, 1:4])
    assert abs(lhs - rhs) < 2e-11
    wrong = direct_frame(y, 1+a*a+a, b, remove=False) - direct_frame(y, 1+a*a, zero, remove=False)
    assert abs(wrong - rhs) > 1e-3

    h = 2*np.pi/L
    z = y.copy()
    # Pure lapse and shift slots and their conjugates cannot affect the test.
    z[:, [4,5,6,15,16,17]] *= 3.5
    np.testing.assert_array_equal(constraints(z), sites)
    # The covariant generators are invariant under an arbitrary lattice U(1) rotation.
    chi = rng.normal(size=L)
    z[:, 7] -= (np.roll(chi, -1) - chi)/h
    for i in (9, 20):
        w = (y[:, i]+1j*y[:, i+1])*np.exp(2j*chi)
        z[:, i], z[:, i+1] = w.real, w.imag
    gauge_error = np.max(abs(constraints(z)-sites))
    assert gauge_error < 2e-11
    # Independent check of the sign and incoming-link average for ordinary shift.
    ordinary = constraints(y, ordinary=True)
    total = sum(b[j, i]*(math.sin(2*h*y[j, 7+i]) +
                math.sin(2*h*y[j-(i == 0), 7+i]))/(4*h)*sites[j, 4]
                for j, i in product(range(L), range(2)))
    assert abs(np.sum((sites[:, 1:4]-ordinary[:, 1:4])*b) - total) < 2e-11
    assert abs(total) > 1e-3
    print("Random fields. Maximum spike error %.3e, frame error %.3e, gauge error %.3e"
          % (spike_error, abs(lhs-rhs), gauge_error))
    print("Negative control. Leaving in the gauge potential gives error %.6g" % abs(wrong-rhs))


def start_test():
    previous = None
    print("Magnetic starts.  L   max|H|       max|My|       max|G|")
    for L in (64, 128, 256, 512):
        h = 2*np.pi/L
        x = h*np.arange(L)
        f, df = 1 + np.sin(x), np.cos(x)
        E = 1 + np.sin(x+h/2)
        rho = 1 + (5*f**2 + 1.25*df**2)/2
        y = np.zeros((L, 22))
        y[:, [0, 1, 2, 4, 9, 11, 20]] = 1.
        y[:, 8], y[:, 14], y[:, 18] = f, -0.5*f**2, E
        y[:, 12] = y[:, 13] = 0.25 + 0.5*rho + y[:, 14]**2
        y[:, 21] = -(E - np.roll(E, 1))/(2*h)
        a = constraints(y)
        assert np.max(abs(a[:, [1, 3, 4]])) < 1e-12
        vals = np.max(abs(a[:, [0, 2]]), axis=0)
        if previous is not None:
            assert np.all((previous/vals > 3.9) & (previous/vals < 4.1))
        previous = vals
        print("               %4d   %.6e  %.6e  %.3e" % (L, *vals, np.max(abs(a[:, 4]))))
        y[:, 21] = -df/2
        raw_gauss = np.max(abs(constraints(y)[:, 4]))
        assert abs(raw_gauss - (1-2*math.sin(h/2)/h)) < 1e-12
        assert raw_gauss > 1e-7


def cubic_test():
    # Endpoint values only. This does not solve the time step.
    for u in (1/4, 1/8, 1/16, 1/32):
        c = 1/(1-u)
        for r in (-u,u):
            y = np.zeros((5, 22))
            y[:, :3] = 1+r
            y[:, 4] = 1+1.5*r
            y[:, 9] = 2*c
            y[:, 11:14] = -c*(1+r/2)/3
            y[:, 20] = -0.5*r
            a = constraints(y, kappa=3, e=1, mu=0.5)
            np.testing.assert_allclose(2*(1+r)**1.5*a[:, 0],
                                       0. if r < 0 else -u**3/(1-u)**2, atol=1e-13, rtol=0)
            np.testing.assert_array_equal(a[:, 1:], 0.)
    print("Homogeneous endpoint density checks passed for four positive step parameters.")


if __name__ == "__main__":
    random_frame_test()
    start_test()
    cubic_test()
    print("All diagnostic checks passed.")
