"""Re-elaborate the algebraic addenda with the published Lean and nine dependency pins."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
VERSION = "68218e876d2a38b1985b8590fff244a83c321783"
SPECS = [
    ("Isotropy.lean", ["ordered_isotropy"], "    a = b ∧ b = c := by", "    a = b ∧ b < c := by"),
    ("Reconstruction.lean", ["remainder", "reconstruction"], "0 < V d U b) := by", "V d U b < 0) := by"),
    ("CommonMetric.lean", ["signed_tests", "common_metric_lower"],
     "= -planeRate v ω r := by", "= planeRate v ω r := by"),
    ("Secant.lean", ["diagonal_obstruction", "weighted_exclusion", "secant_exclusion"],
     "* w j) < w i) : d = 0 := by", "* w j) ≤ w i) : d = 0 := by")
]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def run(what):
    return subprocess.check_output(what, text=True, stderr=subprocess.STDOUT).strip()


def configure():
    exe = shutil.which(os.environ.get("EMKG_LEAN", "lean"))
    require(exe is not None, "Set EMKG_LEAN to the pinned compiler")
    version = run([exe, "--version"])
    require("version 4.31.0," in version and VERSION in version, "Compiler mismatch")
    print(version)
    packages = Path(os.environ["EMKG_LAKE_PACKAGES"]).resolve(strict=True)
    lock = (ROOT / "lake-manifest.json").read_bytes()
    require(hashlib.sha256(lock).hexdigest() == "97f9030933d1d9e31c71bf945043f36426a86ee6ee8e450486b4121dba2134aa", "Lockfile mismatch")
    pins = json.loads(lock)["packages"]
    require(len(pins) == 9, "Expected nine external libraries")
    paths = []
    for pin in pins:
        p = packages / pin["name"]
        repo = ["git", "--no-optional-locks", "-C", str(p)]
        require(run(repo + ["rev-parse", "HEAD"]) == pin["rev"], pin["name"] + " revision")
        require(not run(repo + ["status", "--porcelain"]), pin["name"] + " not clean")
        print(pin["name"], pin["rev"])
        paths.append(str(p / ".lake/build/lib/lean"))
    return [exe, "--trust=0", "-DwarningAsError=true", "-j1"], dict(os.environ, LEAN_PATH=os.pathsep.join(paths))


def compile_source(cmd, env, name, src):
    with tempfile.TemporaryDirectory() as d:
        (Path(d)/name).write_text(src, encoding="utf-8")
        return subprocess.run([*cmd, name], cwd=d, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def check(cmd, env, name, declarations, good, bad):
    raw = (ROOT/name).read_bytes()
    print(name, hashlib.sha256(raw).hexdigest())
    src = raw.decode("utf-8")
    require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b",src), "Review source")
    require(src.count(good) == 1, "Mutation target changed")
    result = compile_source(cmd, env, name, src)
    print(result.stdout.strip())
    require(result.returncode == 0, "Original failed")
    reports = re.findall(r"'Midpoint\.([^']+)' depends on axioms: \[([^\]]+)\]", result.stdout)
    require([d for d,_ in reports] == declarations, "Missing declaration")
    for d, axs in reports:
        require(set(re.split(r",\s*",axs)) <= {"propext","Classical.choice","Quot.sound"}, d)
    altered = compile_source(cmd, env, name, src.replace(good,bad))
    log = altered.stdout
    require(altered.returncode != 0, "Accepted mutation")
    require(not re.search(r"timeout|unknown module|missing data|stack overflow|not found|unexpected token|unknown identifier|missing file|memory limit", log, re.I), log)
    # A parse error or failed import is not a mathematical control.
    require(re.search(r"error: (?:linarith failed|Type mismatch|Application type mismatch|unsolved goals|Tactic .+ failed|failed to prove)", log, re.I), log)
    print("Rejected changed conclusion in",name, flush=True)


if __name__ == "__main__":
    command, environment = configure()
    for spec in SPECS:
        check(command, environment, *spec)
    print("PASS 8 axiom reports, 4 original files, 4 rejected changes")
