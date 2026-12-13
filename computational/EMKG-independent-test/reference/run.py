"""Reproduce the spectral ADM reference, checks, and 22-column arrays.

Run python3 -B run.py --out PATH from this folder. Only NumPy required.
"""
import argparse
import csv
from pathlib import Path
import numpy as np

from adm import COLUMNS, Reference, canonical, coords, magnetic, unpack
from covariant import residuals


T = .04
BASE = (128, 512)
STEPS = (8, 16, 32, 64, 128, 256, 512, 1024)
GRIDS = (16, 24, 32, 40, 48, 64, 96, 128, 192)
STRIDES = (32, 16, 8, 4)
TIMES = {256+r*s for r in range(-4, 5) for s in STRIDES}


def resample(y, m):
    """Trigonometric evaluation on m >= n equally spaced nodes at phase 0."""
    n = len(y)
    if n == m:
        return y
    if n > m or n % 2:
        raise ValueError("use even n <= m")
    F = np.fft.rfft(y, axis=0)
    F[-1] *= .5
    return np.fft.irfft(F, n=m, axis=0) * (m/n)


def stats(a):
    return float(np.sqrt(np.mean(a*a))), float(np.max(np.abs(a)))


def execute(n, steps):
    solver = Reference(n)
    y = magnetic(n)
    fields = {}
    saved, history = [], []
    marks = {}
    for it in range(steps+1):
        if it in (0, steps) or (n, steps) == BASE:
            fields[it] = canonical(y)
        if it % (steps//8) == 0:
            H, M, G, rho = solver.evaluate(y, monitor=True)
            q, K, lapse, beta, A, E, phi, p = unpack(y)
            if not np.all(np.isfinite(y)) or np.linalg.eigvalsh(q).min() <= 0 or lapse.min() <= 0:
                raise RuntimeError("unphysical branch")
            odd = np.column_stack((q[:, 2, :2], K[:, 2, :2], beta[:, 2],
                                   A[:, 2], E[:, 2]))
            if np.max(abs(odd)) > 1e-14:
                raise RuntimeError("nonzero reflection-odd field")
            marks = dict(n=n, steps=steps, t=T*it/steps,
                         min_q_eigen=float(np.linalg.eigvalsh(q).min()),
                         min_lapse=float(lapse.min()), min_energy=float(rho.min()),
                         max_energy=float(rho.max()))
            for key, values in (("H", H), ("Mx", M[:, 0]), ("My", M[:, 1]),
                                ("Mz", M[:, 2]), ("G", G)):
                marks[f"{key}_rms"], marks[f"{key}_max"] = stats(values)
            history.append(marks)
            if (n, steps) == BASE and it == steps:
                for x, h, m, g, energy in zip(coords(n), H, M, G, rho):
                    saved.append(dict(x=x, H=h, Mx=m[0], My=m[1], Mz=m[2], G=g, rho=energy))
        if it < steps:
            y = solver.advance(y, T/steps)
    return fields, history, saved


def write_csv(out, name, rows):
    with (out / name).open("w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def refine(sequence, values, ntest):
    table = []
    prev = None
    for a in sequence:
        diff = resample(values[a], ntest) - resample(values[sequence[-1]], ntest)
        rms, peak = stats(diff)
        row = dict(index=a, rms=rms, max_abs=peak, order="")
        if prev is not None and rms > 0:
            row["order"] = np.log(prev["rms"]/rms)/np.log(a/prev["index"])
        table.append(row)
        prev = row
    return table


def run(out):
    out.mkdir(exist_ok=True, parents=True)
    temporal, spatial, histories = {}, {}, []
    for n, s in sorted({(BASE[0], t) for t in STEPS} | {(g, BASE[1]) for g in GRIDS}):
        f, history, nodes = execute(n, s)
        histories.extend(history)
        if n == BASE[0]:
            temporal[s] = f[s]
        if s == BASE[1]:
            spatial[n] = f[s]
        if (n, s) == BASE:
            ref, times, points = f, history, nodes
    space = refine(GRIDS, spatial, max(GRIDS))
    time = refine(STEPS, temporal, BASE[0])
    write_csv(out, "space.csv", space)
    write_csv(out, "time.csv", time)
    write_csv(out, "constraints.csv", histories)
    write_csv(out, "final_nodes.csv", points)
    cov = [dict(stride=T*r/BASE[1], **residuals(
        {i: ref[256+i*r] for i in range(-4, 5)}, T*r/BASE[1])) for r in STRIDES]
    write_csv(out, "covariant.csv", cov)

    # Raw output on the same grid at the start, initially differentiated,
    # and at the final time. Primary momenta vanish for this continuum model.
    initial = magnetic(BASE[0])
    rhs = canonical(initial, Reference(BASE[0]).evaluate(initial))
    np.save(out / "initial.npy", ref[0])
    np.save(out / "rhs0.npy", rhs)
    np.save(out / "solution.npy", ref[BASE[1]])
    np.save(out / "times.npy", np.stack([ref[j] for j in range(0, BASE[1]+1, BASE[1]//8)]))
    np.save(out / "dense.npy", np.stack([ref[j] for j in range(BASE[1]+1)]))
    (out / "columns.txt").write_text(" ".join(COLUMNS)+"\n")

    # Sanity thresholds are checks of numerical consistency, not error bounds.
    if not all(abs(times[0][key]) < 2e-12 for key in ("H_max", "Mx_max", "My_max", "G_max")):
        raise RuntimeError("invalid initial constraint")
    initial_energy = Reference(BASE[0]).evaluate(initial, monitor=True)[3]
    if not (abs(points[0]["rho"] - initial_energy[0]) > .001 and
            np.max(np.abs(initial_energy[[0, 32]] - [33/8, 11.])) < 1e-12 and
            np.max(np.abs(rhs[[0, 32], 3] - [-1., -4.])) < 1e-12):
        raise RuntimeError("bad initialization or static solution")
    if not (space[0]["rms"] > 100 * space[1]["rms"] > 10000 * space[2]["rms"] and
            space[-2]["max_abs"] < 1.e-10 and time[-2]["max_abs"] < 1.e-10):
        raise RuntimeError("inadequate reference resolution")
    if not all(3.75 < row["order"] < 4.25 for row in time[1:4]):
        raise RuntimeError("time step convergence failed")
    if not all(max(h[a+"_max"] for h in times) < 1.e-10 for a in ("H", "Mx", "My", "Mz", "G")):
        raise RuntimeError("constraint drift")
    for key in ("Einstein", "Maxwell", "KG", "harmonic"):
        if not (cov[-1][key] < 2.e-8 and cov[0][key] > 170*cov[2][key]):
            raise RuntimeError("large covariant residual "+key)
    if not min(cov[-1]["reversed_stress"], cov[-1]["reversed_current"]) > 1:
        raise RuntimeError("sign controls not detected")
    print("PASS 3D geometric evolution with two translational symmetries")
    print("Reported data at n=128, RK4 steps=512, t=0.04")
    print(f"max spatial change to n=192 {space[-2]['max_abs']:.6g}")
    print(f"max temporal change to steps=1024 {time[-2]['max_abs']:.6g}")
    for label in ("H", "Mx", "My", "Mz", "G"):
        key = label + "_max"
        print(f"{label} max over nine checked times {max(h[key] for h in times):.6g}, "
              f"final {times[-1][key]:.6g}")
    print("t=0.02 covariant max residuals from metric, vector and scalar potentials")
    for key, val in cov[-1].items():
        print(f"{key} {val:.6g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    np.seterr(divide="raise", over="raise", invalid="raise")
    run(args.out)
