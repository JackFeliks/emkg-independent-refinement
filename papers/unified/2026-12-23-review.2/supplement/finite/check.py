"""Check path linkage, table bounds, the one-ulp control and every secant round."""
import json
import struct
import sys
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import numpy as np
import run
import exact_matrix as exact

# Strict upper bounds as printed in the manuscript. The last number is
# an upper bound on the jump itself, before division by the budget.
LIMITS = {(32, 1): ("0.000000008300", "0.199869", "0.647129"),
          (32, 4): ("0.339238", "0.487970", "0.201611"),
          (64, 4): ("0.521764", "0.837201", "0.201610"),
          (128, 4): ("0.740168", "0.847809", "0.201609"),
          (256, 16): ("0.409741", "0.836489", "0.053669")}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def record(name):
    return json.loads((HERE / "logs" / (name + ".json")).read_bytes())


def check_paths():
    maxima = record("paths")
    count = 0
    for (L, N), limits in LIMITS.items():
        local_cap, exclusion_cap, jump_cap = map(Q, limits)
        r = record(f"path-{L}-{N}")
        require((r["L"], r["N"], len(r["steps"])) == (L, N, N), "grid")
        k = Q(1, 25*N)
        h_min = Q(2, L) * run.o.PI[0]
        require(jump_cap**2 <= k or (jump_cap**2-k)**2 < h_min, "jump cap")
        previous = None
        for i, row in enumerate(r["steps"], 1):
            require((row["L"], row["N"], row["i"], Q(row["k"])) == (L, N, i, k), "step")
            if previous:
                require(previous == (row["X"], row["old"]), "broken path")
            previous = (row["y"], row["new"])
            local, outer = row["local"], row["exclusion"]
            require(local["status"] == "certified" and 0 <= Q(local["q"]) < local_cap, "local")
            require(0 <= Q(local["jump_upper"]) < jump_cap, "jump")
            require((local["input_hash"], local["output_hash"]) == (row["X"], row["y"]),
                    "local centers")
            if N > 1:
                require((local["old_hash"], local["new_hash"]) == (row["old"], row["new"]),
                        "local radii")
                w = outer["weights"]
                require(len(w) == 22 and min(w) > 0, "field weights")
            else:
                require(local["weighted"] and local["s"] == 8 and
                        Q(local["d"]) + Q(local["b"])*Q(local["e"]) <=
                        Q(local["out"])*(1-Q(local["q"])) and local["out"] <= local["r"],
                        "window enclosure")
            require(0 <= Q(outer["bound"]) <= Q(outer["upper"]) < exclusion_cap, "exclusion")
            count += 1
        require(max(row["exclusion"]["upper"] for row in r["steps"]) == maxima[f"{L}/{N}"],
                "summary mismatch")
        print("PASS local, jump and outer bounds", L, N)
    require(count == 29 and len(maxima) == 5, "incomplete paths")


def check_proposals():
    row = record("path-32-1")["steps"][0]
    x, y = [np.fromfile(HERE / "data" / f"anchored-{name}.bin", "<f8").reshape(32, 22)
            for name in ("x", "y")]
    require((run.digest(x), run.digest(y)) == (row["X"], row["y"]), "control inputs")
    other = y.copy()
    other[0, 0] = np.nextafter(y[0, 0], np.inf)
    require(other[0, 0] > y[0, 0], "identical proposals")
    for p in (y, other):
        gate = run.o.assess(x, p, Q(1, 25))
        require(gate["status"] == "numerical" and gate["guard"] == "within" and
                gate["pair_residual"] < gate["tolerance"], "proposal filter")
        print("Numerical proposal", float(p[0, 0]).hex(),
              "residual", gate["pair_residual"], "tolerance", gate["tolerance"])
    print("PASS two distinct proposals pass the numerical filter")


def transition(Y, E, C, post, repetitions):
    # All arrays have common exponents within each array, possibly different
    # from one another. Align the boxes exactly and never round the products.
    n = exact.n
    c, cb = C
    scale = max(b for _, b in (Y, E, post))

    def pairs(arg):
        a, bits = arg
        return [(a[i] << (scale-bits), a[i+1] << (scale-bits)) for i in range(0, 2*n, 2)]

    before, small, after = map(pairs, (Y, E, post))
    require(all(l <= u for l, u in before + small + after), "interval order")
    bound = [max(u-p, v-l) for (l, u), (p, v) in zip(before, small, strict=True)]
    extra = 0
    for _ in range(repetitions):
        bound = [min(z << cb, sum(a*b for a, b in zip(c[n*i:n*(i+1)], bound, strict=True)))
                 for i, z in enumerate(bound)]
        extra += cb
    for j in range(n):
        (l, u), (p, v), (a, b) = before[j], small[j], after[j]
        lo = max(l << extra, (p << extra) - bound[j])
        hi = min(u << extra, (v << extra) + bound[j])
        require(l <= a <= b <= u and (a << extra) <= lo <= hi <= (b << extra),
                ("unsafe refinement", j))


def check_secants():
    r = record("anchored")
    rows = r["steps"]
    require(r["pieces"] == 16 and r["count"] == 10 and len(rows) == 3 and
            r["passed"] and r["initial"] == rows[0]["box"], "secant procedure")
    n = exact.n
    a, ab = exact.get("anchored-A", n*n, r["A"])
    small = exact.get("anchored-small", 2*n, r["small"])
    path = record("path-32-1")["steps"][0]
    end = path["exclusion"]
    require(end["bound"] == rows[-1]["q"] and end["rounds"] == len(rows), "final bound")
    barrier = record("absolute-barrier")
    require(Q(end["barrier"]) == Q(barrier["lower"]) > Q(1007, 1000) and
            len(barrier["weights"]) == n and min(barrier["weights"]) > 0, "barrier")
    for h, row in enumerate(rows):
        tag = f"anchored-{h}-"
        y = exact.get(tag+"Y", 2*n, row["box"])
        j, jb = exact.get(tag+"J", 2*n*5*22, row["J"])
        c, cb = exact.get(tag+"C", n*n, row["C"])
        w = row["integers"]
        require(row["it"] == h and min(c) >= 0 and len(w) == n and min(w) > 0 and
                sha256(struct.pack("<704q", *w)).hexdigest() == row["w"], "weights or matrix")
        cols = exact.rearrange(j)
        worst = Q(0)
        for i in range(n):
            ar = a[n*i:n*(i+1)]
            for t, col in enumerate(cols):
                envelope = exact.entry(ar, i, t, col, ab, jb)
                require((envelope << cb) <= (c[i*n+t] << (ab+jb)), ("cover", h, i, t))
            total = sum(v*z for v, z in zip(c[i*n:n*(i+1)], w, strict=True))
            worst = max(worst, Q(total, w[i] << cb))
        require(worst <= Q(row["q"]) and (worst < 1) == row["passed"] == (h == 2),
                ("row sums", h))
        if h < 2:
            require(row["refined"] == rows[h+1]["box"], "unlinked refinement")
            post = exact.get(f"anchored-{h+1}-Y", 2*n, row["refined"])
            transition(y, small, (c, cb), post, r["count"])
        print("PASS secant round", h+1, "entries", n*n, "rows", n, "maximum", float(worst))
    print("PASS three covers and both ten-pass refinements")


if __name__ == "__main__":
    check_paths()
    check_proposals()
    check_secants()
