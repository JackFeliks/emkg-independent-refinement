"""Reproduce the reduced homogeneous midpoint benchmark with the Python stdlib."""
from decimal import Decimal as D, localcontext
import argparse
import csv
import io
import math
from pathlib import Path
from solve import KAPPA, MASS, ZERO, density, initial, norm_inf, rates, step

HERE = Path(__file__).resolve().parent
PI = D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798214808651328230664709")


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def fmt(x):
    return format(x, ".22E") if x else "0"


def table(rows):
    f = io.StringIO()
    out = csv.writer(f, lineterminator="\n")
    for row in rows:
        out.writerow([fmt(x) if isinstance(x, D) else x for x in row])
    return f.getvalue()


def lagrangian(x, v):
    """Independent velocity-space action at general diagonal data."""
    a, b, c, N, phi = x
    volume = (a*b*c).sqrt()
    H = [dq / (2*N*q) for q, dq in zip(x[:3], v[:3])]
    invariant = -2 * (H[0]*H[1] + H[0]*H[2] + H[1]*H[2])
    harmonic = (v[3] / N**2 - sum(H))
    return volume*N*((invariant + harmonic**2/2) / KAPPA
                     + ((v[4]/N)**2 - (MASS*phi)**2)/2)


def action_check():
    """Ten anisotropic finite-difference checks of the Euler–Lagrange rates."""
    z = tuple(map(D, "0.91 1.07 1.14 -0.5 0.18 -0.42 1.3 0.22 1.2 -0.7".split()))
    f = rates(z)
    i = [0, 1, 2, 6, 8]
    j = [3, 4, 5, 7, 9]
    x = [z[k] for k in i]
    v = [f[k] for k in i]
    delta = D("1e-31")
    errs = []
    for arg, target in ((x, [f[k] for k in j]), (v, [z[k] for k in j])):
        for r, ref in enumerate(target):
            orig = arg[r]
            arg[r] = orig + delta
            up = lagrangian(x, v)
            arg[r] = orig - delta
            down = lagrangian(x, v)
            arg[r] = orig
            errs.append((up - down) / (2*delta) - ref)
    err = norm_inf(errs)
    require(err < D("1e-58"), "finite-difference Lagrangian derivatives")
    return err


def single_steps():
    rows = [["case", "u_power", "u", "k", "iterations", "residual_inf",
             "C_initial", "C_end", "s_end", "C_velocity_end", "integral_C_over_k3",
             "absolute_error_vs_limit", "local_order"]]
    state_rows = [["case", "u_power", "k", "which", "q1", "q2", "q3", "pi1", "pi2",
                   "pi3", "lapse", "s", "phi", "p"]]
    checks = []
    vol = (2*PI)**3
    target = -vol / 16
    max_ratio_error = ZERO
    max_tolerance_shift = ZERO
    max_initial = ZERO
    max_residual = ZERO
    for case in ["varying", "fixed", "wrong_driver"]:
        last = None
        for j in [2,3,4,5,6,8,10,12,16,20,24,28,32,40,48]:
            u = D(2)**(-j)
            k = 2*u*(1-u)
            x = initial(ZERO if case == "fixed" else u)
            alpha = -1 if case == "wrong_driver" else 1
            try:
                y, err, it = step(x, k, D("1e-80"), alpha)
            except ArithmeticError as exc:
                # The exploratory coarse fixed start has no local-root guarantee.
                if case != "fixed" or j != 2:
                    raise
                checks.append(f"Coarse fixed datum k=3/8, undamped Newton failure. {exc}.")
                continue
            Cx, Cy = density(x), density(y)
            require(max(abs(Cx), err) < D("1e-79"), "initial zero and Newton residual")
            require(min(y[:3]) > 0 and y[6] > 0 and Cy < 0, "domain or sign")
            ratio = vol*Cy/k**3
            # This is the first point where the varying-family oracle is used.
            expected = target / ((1+u)**3).sqrt() / (1-u)**5
            if case == "varying":
                max_ratio_error = max(max_ratio_error, abs(ratio-expected))
                require(abs(ratio - expected) < D("1e-41"), "varying finite step ratio")
                require(abs(y[7]) < D("1e-78"), "unexpected primary error")
                require(abs(Cy-density(y, True)) < D("1e-78"), "unprojected mismatch")
            elif case == "wrong_driver" and j == 3:
                require(abs(ratio - expected) > 1, "wrong slicing undetected")
                checks.append("Wrong slicing u=1/8, integrated scaled value " + fmt(ratio) +
                              ", predicted " + fmt(expected) + ".")
            # Repeat with higher precision and a tighter nonlinear tolerance.
            with localcontext() as high:
                high.prec = 120
                y2, _, _ = step(initial(ZERO if case == "fixed" else u),
                                k, D("1e-101"), alpha)
                ratio2 = (2*PI)**3*density(y2)/k**3
                max_tolerance_shift = max(max_tolerance_shift, abs(ratio-ratio2))
            max_initial = max(max_initial, abs(Cx))
            max_residual = max(max_residual, err)
            order = "" if last is None else "%.12f" % (
                math.log(float(last[1] / Cy)) / math.log(float(last[0] / k)))
            last = (k, Cy)
            Cv = density(y, True) if alpha == 1 else ""
            rows.append([case, j, u, k, it, err, Cx, Cy, y[7], Cv, ratio, abs(ratio-target), order])
            for which, z in (("x", x), ("y", y)):
                state_rows.append([case,j,k,which,*z])
        require(abs(ratio-target) < D("1e-11") and abs(float(order)-3)<1e-8, "one-step asymptotic")
        checks.append(f"{case} finest integral C/k^3 = {fmt(ratio)}, order {order}.")
    require(max_tolerance_shift < D("1e-41"), "solver tolerance cross-check")
    checks.extend(("Target integrated cubic coefficient = " + fmt(target),
                   "Maximum |initial C| = " + fmt(max_initial),
                   "Maximum midpoint residual infinity norm = " + fmt(max_residual),
                   "Maximum absolute varying-family finite-step ratio error = " + fmt(max_ratio_error),
                   "Maximum absolute change of scaled ratio at 120 digits = " + fmt(max_tolerance_shift)))
    return table(rows), table(state_rows), checks


def many_steps():
    rows = [["T", "steps", "k", "max_newton_residual", "max_iterations", "C_end",
             "s_end", "C_velocity_end", "peak_absolute_C", "C_over_Tk2",
             "integral_C_over_k2", "order_C", "order_velocity_C"]]
    checks = []
    for exponent in (4, 7, 10):
        T = D(2)**(-exponent)
        last = None
        for n in (4, 8, 16, 32, 64, 128, 256):
            k = T/n
            z = initial(ZERO)
            peak = residual = ZERO
            iterations = 0
            for _ in range(n):
                z, err, it = step(z, k, D("1e-48"))
                residual = max(err, residual)
                iterations = max(iterations, it)
                peak = max(peak, abs(density(z)))
            c = density(z)
            cv = density(z, True)
            require(c<0 and cv<0, "multi-step sign")
            order = "" if not last else "%.10f" % math.log2(float(last[0]/c))
            order_v = "" if not last else "%.10f" % math.log2(float(last[1]/cv))
            last = (c, cv)
            rows.append([T, n, k, residual, iterations, c, z[7], cv, peak, c/(T*k*k),
                         (2*PI)**3*c/k**2, order, order_v])
        require(abs(float(order)-2) < 0.0001 and abs(float(order_v)-2)<0.0001,
                "fixed-time order")
        checks.append(f"Fixed T={T}, finest C/(T k^2) = {fmt(c/(T*k*k))}, order {order}.")
    return table(rows), checks


def results():
    with localcontext() as ctx:
        ctx.prec = 96
        err = action_check()
        a, b, checks = single_steps()
        checks.insert(0, "Maximum anisotropic action derivative error = " + fmt(err))
        ctx.prec = 64
        c, more = many_steps()
    return {"one_step.csv": a, "states.csv": b, "fixed_time.csv": c,
            "checks.txt": "\n".join(checks + more + ["PASS numerical checks"]) + "\n"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare deterministic outputs to stored files")
    options = parser.parse_args()
    outputs = results()
    for file, text in outputs.items():
        path = HERE / file
        if options.check:
            require(path.read_bytes() == text.encode("utf-8"), "output changed in " + file)
        else:
            path.write_bytes(text.encode("utf-8"))
    print(outputs["checks.txt"], end="")
