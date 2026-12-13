"""Check the distributed artifacts locally. No compilation or network access."""
import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "computational" / "solver" / "results"


def require(ok, label):
    if not ok:
        raise ValueError(label)


def inventory():
    names = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        require(name not in names and re.fullmatch("[a-f0-9]{64}", digest),
                f"Bad manifest record for {name}")
        require(path.is_file() and path.resolve() == path and ROOT in path.parents,
                f"Missing or redirected file {name}")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"SHA-256 mismatch in {name}")
        names.add(name)
    # Check all regular distribution files, excluding local tool caches.
    def visit(folder):
        for p in folder.iterdir():
            if p.name in {".git", ".lake", "__pycache__", ".DS_Store"}:
                continue
            require(not p.is_symlink(), f"Symbolic link in source tree {p}")
            if p.is_dir():
                yield from visit(p)
            elif p != ROOT / "SHA256SUMS":
                yield p.relative_to(ROOT).as_posix()
    diff = set(visit(ROOT)) ^ names
    require(not diff, f"Run in a clean source tree. Unexpected inventory: {sorted(diff)[:5]}")
    print(f"PASS {len(names)} files in the distribution manifest", flush=True)


def check_run(record, key, bound, jump):
    """Check links in the recorded chain and the rounded limits quoted in B."""
    n = record["N"]
    label = f'{record["L"]}/{n}'
    require(record["status"] == "certified" and record["accepted"] == n
            and record["T"] == record["time_reached"] == "1/25"
            and len(record["attempts"]) == 1, label)
    rows = record["attempts"][0]["steps"]
    require(len(rows) == n, label)
    last = record["initial_hash"]
    radius = None
    for i, row in enumerate(rows, 1):
        where = f"{label} step {i}"
        a = row[key]
        require(row["i"] == i and row["gate"]["status"] == "numerical"
                and row["gate"]["guard"] == "within", where + " gate")
        require(a["status"] == "certified" and 0 <= a["q"] <= bound
                and 0 <= a["jump_upper"] <= jump, where + " enclosure")
        require(a["input_hash"] == last and (radius is None or a["old_hash"] == radius),
                where + " chain")
        last, radius = a["output_hash"], a["new_hash"]
        if key == "component":
            b = row["isolation"]
            limit = {128: 0.340, 256: 0.651}[record["L"]]
            require(b["status"] == "at_most_one" and 0 <= b["q"] <= limit
                    and b["input_hash"] == a["input_hash"] and b["old_hash"] == a["old_hash"],
                    where + " isolation")
        else:
            require(Fraction(a["k"]) == Fraction(1, 200) and len(a["radii"]) == 22,
                    where + " field enclosure")
    scope = "sector isolation" if key == "component" else "local boxes only"
    print(f"PASS {label} · {len(rows)} linked records · {scope}", flush=True)


def numerical_records():
    cases = json.loads((RESULTS / "uniqueness.json").read_bytes())
    indexed = {(x["L"], x["N0"]): x for x in cases}
    require(len(cases) == len(indexed) == 7, "Seven isolation runs expected")
    for l, gamma in ((128, 0.177), (256, 0.276)):
        r = indexed.pop((l, 32))
        require(r["N"] == 32 and r["unique_in_sector"] is True, f"Isolation at {l}/32")
        check_run(r, "component", gamma, 0.027127)
    counts = {(32, 1): 0, (32, 4): 2, (64, 4): 0, (128, 4): 0, (256, 16): 10}
    for case, count in counts.items():
        r = indexed[case]
        require(r["status"] == "undecided" and r["unique_in_sector"] is False
                and r["accepted"] == count, f"Undecided isolation trial {case}")
    big = json.loads((RESULTS / "validated8192.json").read_bytes())
    require((big["L"], big["N"]) == (8192, 8) and not big.get("unique_in_sector"),
            "Unexpected large-grid scope")
    check_run(big, "fields", 0.738, 0.105074)
    with (RESULTS / "matched_steps.csv").open(newline="", encoding="utf-8") as f:
        paired = list(csv.DictReader(f))
    require(len(paired) == 8 and all(float(t["retry_obs"]) > float(t["plain_obs"])
                                     for t in paired), "Matched-step RMS records")
    print("PASS five undecided isolation trials and eight matched-step comparisons")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("Run python3 -B reproduce.py without arguments. See REPRODUCTION.md for live builds.")
    inventory()
    for script, args in [("verification/verify.py", []), ("computational/replay.py", ["verify"])]:
        subprocess.run([sys.executable, "-B", script, *args], cwd=ROOT, check=True)
    numerical_records()
    print("PASS offline records only. For new calculations and proof builds see REPRODUCTION.md.")
