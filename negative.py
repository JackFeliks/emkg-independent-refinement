"""Recheck original proofs and reject six isolated mathematical substitutions.

Each change is to a claim, Hamiltonian expression, or evolution rule. The
test measures sensitivity of that proof. Failure to prove a changed claim
does not by itself prove the mathematical negation of the changed claim.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile
import check


CASES = [
    ('RegSeedHessian', 'power (lap (axis L) u) := by', '2 * power (lap (axis L) u) := by', 'double the Laplacian side of the discrete Hessian identity'),
    ('RegGradMove', "(hdif : ‖d'-d‖ ≤ C*h^2)", "(hdif : ‖d'-d‖ ≤ C*h)", 'weaken control of the mixed derivative by one spatial power'),
    ('RegRefMixed', '≤ C*(spacing n)^2 := by', '≤ C*(spacing n)^3 := by', 'demand a cubic mixed increment on the comparison'),
    ('RegScatterCost', '((180*L)^2 * 7^3)', '((180*L)^2 * 7^2)', 'omit one layer of the discrete stencil budget'),
    ('RegSum', '(1+3*P))*((∑ i, a i)', '(1+2*P))*((∑ i, a i)', 'charge only two of the three coupled residuals'),
    ('RegSlope', '≤ R*(spacing n)^2 ∧', '≤ R*(spacing n)^3 ∧', 'claim another order in the RMS slope estimate'),
]

EXPECTED = {
    'RegSeedHessian': '33:36: error: unsolved goals',
    'RegGradMove': '74:78: error: unsolved goals',
    'RegRefMixed': '39:6: error: Tactic `rewrite` failed',
    'RegScatterCost': '74:64: error: unsolved goals',
    'RegSum': '23:2: error: linarith failed',
    'RegSlope': '43:10: error: Application type mismatch',
}

def test(work):
    src, pins, _, _ = check.sources()
    cmd, env = check.config(work, pins, log=False)
    def one(case):
        name, before, after, label = case
        code = src[name].decode("utf-8")
        check.require(code.count(before) == 1, "Mutation anchor " + name)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / (name + ".lean")
            path.write_bytes(src[name])
            check.run(cmd + [path.name], env, d)
            clean = check.sha(path.read_bytes())
            path.write_bytes(code.replace(before, after).encode("utf-8"))
            p = subprocess.run(cmd + [path.name], cwd=d, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            report = p.stdout
            check.require(p.returncode == 1 and not re.search(
                r"unknown module|unknown identifier|missing data|timeout|heartbeat|unexpected token|"
                r"object file|failed to load|stuck at|stack overflow|maximum recursion|"
                r"failed to synthesize|invalid field|end of input|parser error", report, re.I),
                report[:800])
            errors = [line for line in report.splitlines()
                      if line.startswith(path.name + ":") and "error:" in line]
            check.require(errors and EXPECTED[name] in errors[0], report[:800])
            return name, clean, check.sha(path.read_bytes()), label, errors[0][:180]

    # Keep the transcript ordered regardless of compiler scheduling.
    jobs = max(1, int(os.environ.get("EMKG_JOBS", "2")))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for name, clean, bad, label, diag in pool.map(one, CASES):
            print("ACCEPT", name, clean, flush=True)
            print("REJECT", name, bad, label, flush=True)
            print("  ", diag, flush=True)
    print("PASS six clean controls and six rejected mutations")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", type=Path, required=True)
    test(ap.parse_args().work.resolve())
