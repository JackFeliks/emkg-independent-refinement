"""Check the chart-clearance lemma after the audited fresh build of paper A."""
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PROOF = HERE / "TransferClearance.lean"
CONFIG = HERE.parent / "algebra" / "check_addenda.py"
REGPATH = "1ab1615bccaeecae84316a1061855a5d329d214f9b227f60910db451875390af"
SOURCE = "f9b1e70c9e8d030c7390db27f085bf92b007912ae061f93ead71ddb2ff6cb1c3"
NAME = "EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_path_clearance"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    if len(sys.argv) != 1 or not __debug__:
        raise SystemExit("Use python3 -IB check_clearance.py without arguments")
    spec = importlib.util.spec_from_file_location("algebra_checks", CONFIG)
    checks = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checks)
    require = checks.require
    root = Path(os.environ["EMKG_A_BUILD"]).resolve(strict=True)
    require(sha(root / "new/RegPath.lean") == REGPATH, "Unrecognized RegPath input")
    raw = PROOF.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SOURCE, "Unrecognized clearance source")
    print("RegPath.olean", sha(root / "new/RegPath.olean"))
    print(PROOF.name, SOURCE)
    cmd, env = checks.configure()
    env["LEAN_PATH"] = os.pathsep.join([str(root/"new"), str(root/"base"), env["LEAN_PATH"]])
    text = raw.decode("utf-8")
    require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b", text), "Review source")
    good = "∧ 0 < ρ ∧ ∃ n₀"
    bad = "∧ ρ < 0 ∧ ∃ n₀"
    require(text.count(good) == 1, "Changed mutation site")
    answer = checks.compile_source(cmd, env, PROOF.name, text)
    print(answer.stdout.strip())
    require(answer.returncode == 0, "Original failed")
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", answer.stdout)
    require(len(reports) == 1 and reports[0][0] == NAME, "Unexpected axiom report")
    require(set(re.split(r",\s*",reports[0][1])) <= {"propext","Classical.choice","Quot.sound"},
            "Unexpected axioms")
    failure = checks.compile_source(cmd, env, PROOF.name, text.replace(good,bad))
    print(failure.stdout.strip())
    diagnostic = " ".join(failure.stdout.split())
    expected = ("TransferClearance.lean:35:19: error: Application type mismatch: "
                "The argument half_pos hr has type 0 < ρ / 2 but is expected "
                "to have type ρ / 2 < 0 in the application And.intro (half_pos hr)")
    require(failure.returncode != 0 and diagnostic.count("error:") == 1 and expected in diagnostic,
            "Expected failure at the clearance sign")
    require(not re.search(r"timeout|unknown module|missing data|stack overflow|not found|unexpected token|unknown identifier|missing file|memory limit", failure.stdout, re.I),
            "Failed outside the intended proof")
    print("PASS same-chart clearance, 1 axiom report, 1 rejected sign change")


if __name__ == "__main__":
    main()
