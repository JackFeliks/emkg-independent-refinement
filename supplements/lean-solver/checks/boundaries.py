"""Small tests of the shipped CLI. Run after sh build.sh in a disposable copy."""
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory
import numpy as np

EXE = Path(__file__).resolve().parents[1] / "build/emkg-run"


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def exercise(root):
    def command(mode, l, n, *options, status=0):
        p = subprocess.run([EXE, mode, str(l), str(n), *options], cwd=root,
                           capture_output=True, text=True, timeout=180)
        require(p.returncode == status and not p.stderr, (mode, p.returncode, p.stderr[:300]))
        return [json.loads(row) for row in p.stdout.splitlines()]

    def array(name):
        return np.load(root / name, allow_pickle=False)

    command("seed", 8, 32, "--out", "seed.npy")
    x = array("seed.npy")
    require(x.shape == (8, 22) and np.isfinite(x).all(), "seed shape")
    records = command("validate", 8, 32, "--input", "seed.npy", "--path", "centres.npy")
    end = records[-1]
    require(len(records) == 33 and end["status"] == "included" and end["steps"] == 32
            and end["seed"] == "binary64" and end["incoming"] == [0] * 176, "input convention")
    centres = array("centres.npy")
    require(centres.shape == (33, 8, 22) and np.array_equal(x, centres[0])
            and np.isfinite(centres).all(), "exported centres")
    for step, row in enumerate(records[:-1], 1):
        require(row["step"] == step and row["denominator"] == 2**128, "report indices")
        columns = [row[key] for key in ("base", "tangent", "image", "radii")]
        require(all(len(c) == x.size for c in columns), "width lengths")
        require(all(b + t == a < r for b, t, a, r in zip(*columns)), "strict inclusion")
        require(row["jump_sq"] <= row["budget_sq"], "jump")
    print("PASS validate --input, 32 included steps, 176 zero initial widths, 33 centres")

    wide = command("validate-wide", 8, 2, "--T", "1/400")[-1]
    require(wide["wide"] and wide["status"] == "included" and wide["seed"] == "projected",
            "wide search")
    for mode, count in (("baseline", 2), ("double", 4)):
        end = command(mode, 8, 2, "--T", "1/400")[-1]
        require(end["status"] == "unfiltered" and end["steps"] == count, mode)
    np.save(root / "widths.npy", np.full_like(x, 2.0**-40))
    box = command("box", 8, 32, "--input", "seed.npy", "--pair", "seed.npy",
                  "--radii", "widths.npy")[-1]
    require(box["status"] == "inside" and box["checked"] == 176, "inside")
    z = x.copy()
    z[0, 0] += 2.0**-38
    np.save(root / "outside.npy", z)
    bad = command("box", 8, 32, "--input", "outside.npy", "--pair", "seed.npy",
                  "--radii", "widths.npy", status=2)[-1]
    require(bad["status"] == "failed", "outside")
    print("PASS validate-wide, baseline, double and inside/outside box")

    for label, value, reason in (("large", 1e200, "domain overflow"),
                                 ("nan", np.nan, "x_nonfinite")):
        z = x.copy()
        z[0, :2] = value
        np.save(root / "z.npy", z)
        r = command("stop", 8, 32, "--input", "z.npy", "--out", "invalid.npy",
                    "--path", label + ".npy", status=2)[-1]
        require(r["steps"] == 0 and r["status"] == "undecided" and r["reason"] == reason,
                label)
        require(not (root / "invalid.npy").exists() and array(label + ".npy").shape == (0, 8, 22),
                "invalid seed path")
    r = command("stop", 128, 1, "--path", "rejected.npy", "--out", "invalid.npy", status=2)[-1]
    require(r["reason"] == "jump" and r["steps"] == 0 and array("rejected.npy").shape == (1, 128, 22)
            and not (root / "invalid.npy").exists(), "rejected first proposal")
    print("PASS finite overflow vs nonfinite input, empty vs seed-only paths")


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        exercise(Path(d))
