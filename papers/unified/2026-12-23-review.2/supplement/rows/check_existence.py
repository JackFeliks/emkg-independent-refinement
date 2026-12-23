"""Check the real-valued row implication against the pinned algebra dependencies."""
import hashlib
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PINS = ROOT.parent / "algebra" / "check_addenda.py"
SOURCES = ("RowBridge", "RowExistence", "RowBoundary")
EXPECTED = {
    "RowBridge": ["sound", "specimen", "boundaries"],
    "RowExistence": ["root_of_checked_rows"],
    "RowBoundary": ["accepted_boundary", "rejected_boundary"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check():
    command, env = runpy.run_path(str(PINS))["configure"]()
    with tempfile.TemporaryDirectory() as work:
        env["LEAN_PATH"] = work + os.pathsep + env["LEAN_PATH"]

        def lean(name, source):
            (Path(work) / (name + ".lean")).write_text(source, encoding="utf-8")
            return subprocess.run(
                [*command, "-o", name + ".olean", name + ".lean"], cwd=work, env=env,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )

        for name in SOURCES:
            raw = (ROOT / (name + ".lean")).read_bytes()
            print(name, hashlib.sha256(raw).hexdigest())
            source = raw.decode("utf-8")
            require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b", source),
                    "Review source " + name)
            result = lean(name, source)
            print(result.stdout.strip())
            require(result.returncode == 0, name + " did not compile")
            lines = result.stdout.strip().splitlines()
            require(len(lines) == len(EXPECTED[name]), name + " unexpected report count")
            for line, decl in zip(lines, EXPECTED[name]):
                prefix = f"'RowBridge.{decl}' "
                require(line.startswith(prefix), "Missing report for " + decl)
                report = line[len(prefix):]
                if report == "does not depend on any axioms":
                    continue
                m = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", report)
                require(name != "RowBridge" and m and set(m[1].split(", ")) <= ALLOWED, line)

        # Tighten the uniform bound by one integer unit. The constant update
        # of accepted_boundary shows the stronger assertion cannot hold.
        src = (Path(work) / "RowExistence.lean").read_text(encoding="utf-8")
        for target in ("‖T y‖ ≤ 65535 / 65536", "≤ 65535 / 65536 := by linarith [total i]"):
            require(src.count(target) == 1, "Changed mutation site")
            src = src.replace(target, target.replace("65535", "65534"))
        changed = lean("BadImage", src)
        errors = [line for line in changed.stdout.splitlines() if "error" in line]
        require(changed.returncode != 0 and len(errors) == 1 and
                re.match(r"BadImage\.lean:\d+:\d+: error: linarith failed", errors[0]),
                "Unexpected mutation result\n" + changed.stdout)
        print(errors[0])
    print("PASS 6 axiom reports, 2 boundary examples, 1 rejected change")


if __name__ == "__main__":
    check()

