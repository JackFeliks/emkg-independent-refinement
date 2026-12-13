"""Check the frozen proof inputs, evidence links and archived transcripts offline."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from itertools import groupby
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RECORDS = HERE / "A-records"
PROOF = "0493c2f4805d7c3bda1bbdd84eea085d59c443a6a3f2e43a7a0073899366c49f"
INDEX = "34ee4879f7f83c51f0eb6a79e583d02f2a32783175ad320477b5c5ec02fe6329"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path, digest):
    require(path.is_file() and path.resolve() == path and ROOT in path.parents,
            f"Missing or redirected file: {path}")
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"SHA-256 mismatch: {path}")
    return data


def manifest(data, count):
    entries = {}
    for line in data.decode("utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in entries and re.fullmatch("[0-9a-f]{64}", digest),
                f"Bad manifest entry: {name}")
        entries[name] = digest
    require(len(entries) == count, f"Expected {count} files, found {len(entries)}")
    return entries


def proof_inputs():
    original = manifest(read(HERE / "proof-31ed91ce9078.sha256", PROOF), 1265)
    for name, digest in original.items():
        read(ROOT / ("PROOF.md" if name == "README.md" else name), digest)
    print("PASS 1,266 original proof files including the archived manifest", flush=True)
    subprocess.run([sys.executable, "-B", "check.py", "--offline"], cwd=ROOT, check=True)
    active = manifest((RECORDS / "ACTIVE_SOURCES.sha256").read_bytes(), 1242)
    require({"lean/" + n: d for n, d in active.items()} ==
            {n: d for n, d in original.items() if n.startswith("lean/") and n.endswith(".lean")}, "Research source list")
    first = (RECORDS / "first/objects.sha256").read_bytes()
    require(first == (RECORDS / "second/objects.sha256").read_bytes(), "Object lists differ")
    require(set(manifest(first, 1242)) == {Path(n).stem + ".olean" for n in active},
            "Unexpected object names")
    print("PASS 1,242 active sources and two matching lists of object hashes", flush=True)


def render(rows):
    """Make every locator clickable in the repository browser."""
    lines = ["# Claims and evidence", "",
             "Jacek Feliks · 13 December 2026", "",
             "Each link opens a declaration or an entire record. Section numbers refer to the",
             "corresponding manuscript. The [index](claim-index.tsv) gives exact paths, line",
             "numbers and file hashes. See [verification](README.md) for scope and checks.", "",
             "[Paper A](#paper-a) · [Paper B](#paper-b)"]
    for paper, group in groupby(rows, lambda r: r["paper"]):
        lines += ["", "## Paper " + paper, "",
                  "| Location | Claim or check | Evidence |", "|---|---|---|"]
        for (location, claim), refs in groupby(group, lambda r: (r["table_or_section"], r["claim"])):
            if location[0].isdigit():
                location = "§" + location
            links = []
            for row in refs:
                label = row["entry_point"]
                path = Path(row["path"])
                if label == "SHA256SUMS":
                    label = "proof manifest"
                elif label == "manifest":
                    label = path.name
                if row["line"]:
                    label += " L" + row["line"]
                rel = path.relative_to("verification") if path.parts[0] == "verification" else Path("..") / path
                anchor = "#L" + row["line"] if row["line"] else ""
                links.append(f"[`{label}`]({rel.as_posix()}{anchor})")
            lines.append(f"| {location} | {claim} | " + " · ".join(links) + " |")
    return "\n".join(lines) + "\n"


def index():
    data = read(HERE / "claim-index.tsv", INDEX).decode("utf-8")
    rows = list(csv.DictReader(data.splitlines(), delimiter="\t"))
    require(Counter(row["paper"] for row in rows) == {"A": 91, "B": 69}, "Locator count")
    for row in rows:
        path = ROOT / row["path"]
        body = read(path, row["sha256"])
        if row["line"]:
            lines = body.decode("utf-8").splitlines()
            num = int(row["line"])
            leaf = re.escape(row["entry_point"].split(".")[-1])
            require(1 <= num <= len(lines) and re.search(r"\b" + leaf + r"\b", lines[num - 1]),
                    f"Unexpected symbol at {path}:{num}")
    require((HERE / "claims.md").read_text(encoding="utf-8") == render(rows),
            "Clickable table differs from the checked locators")
    print("PASS 160 evidence links, file hashes and applicable line checks (A 91, B 69)", flush=True)


def transcripts(quick):
    for run in ("first", "second"):
        folder = RECORDS / run
        paths = [folder / "build.txt", folder / "controls.txt"]
        for script, expected in [("audit.py", "checked.txt"), ("tests/test_audit.py", "regressions.txt")]:
            if quick and script.startswith("tests/"):
                continue
            result = subprocess.check_output([sys.executable, "-B", script, *paths], cwd=ROOT, text=True)
            record = (folder / expected).read_text(encoding="utf-8")
            # checked.txt also records reader queries from the live Lean build.
            if expected == "checked.txt":
                record = "".join(record.splitlines(keepends=True)[:4])
            require(result == record, f"Transcript comparison failed for {run}/{script}")
            print(f"PASS {run}/{script}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="skip the altered-log regression tests")
    args = parser.parse_args()
    index()
    proof_inputs()
    transcripts(args.quick)
    print("PASS archived evidence checks" + (" (regressions skipped)" if args.quick else ""))
