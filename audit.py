"""Check the two build transcripts, optionally testing a reader's corollary with Lean."""
import argparse
from pathlib import Path
import re
import check
import negative

require = check.require
sha = check.sha
# Sorted, fully qualified AXIOMS lines, each including the final LF.
AXIOMS = "e67561edcacf728e3ffc20f931a0d8187bb90c452e526f9a071cf691a9ebcd83"
RUNTIME = {
    "EMKG.Full.Geometry.Charged.Jets.Cauchy.evolve._unsafe_rec",
    "Repair.Matter.differences._unsafe_rec",
    "Repair.OuterIncidence.word._unsafe_rec",
    "Repair.PoissonBound.jet._unsafe_rec",
    "EMKG.Full.Geometry.Charged.Jets.D._unsafe_rec",
    "EMKG.Full.Geometry.Charged.Jets.Torus.jet._unsafe_rec",
    "EMKG.Full.Geometry.Charged.Jets.Torus.liftedJet._unsafe_rec",
    "EMKG.Full.Geometry.Charged.Jets.Torus.words._unsafe_rec",
    "EMKG.Uniform.Variation.iter._unsafe_rec",
}


def inspect(log):
    src, pins, new, deps = check.sources()
    lines = iter(log.read_text().splitlines())
    require(next(lines, "") == "Prior SHA256 " + check.FROZEN, "Wrong baseline")
    require(re.fullmatch(r"Lean \(version 4\.31\.0, [^,]+, commit " + check.COMMIT +
                         r", Release\) " + re.escape(" ".join(check.FLAGS)),
                         next(lines, "")), "Lean version or flags")
    for p in pins:
        require(next(lines, "") == "Dependency " + p["name"] + " " + p["rev"], p["name"])

    built, reports, names = set(), [], set()
    for _ in src:
        line = next(lines, "")
        row = line.split(" ")
        require(len(row) == 3 and row[0] == "PASS", "Expected module entry " + line)
        _, n, digest = row
        require(n in deps and n not in built and digest == sha(src[n]), line)
        require(deps[n] <= built, "Build order for " + n)
        built.add(n)
        if n in new:
            for request in re.findall(r"^#print axioms (\S+)", src[n].decode(), re.M):
                item = next(lines, "")
                m = re.fullmatch(r"AXIOMS (\S+) \[([^]]*)\]", item)
                require(m and (m[1] == request or m[1].endswith("." + request))
                        and set(filter(None, m[2].split(", "))) <= check.ALLOWED, item)
                names.add(m[1])
                reports.append(item)
    require(built == deps.keys(), "Coverage")
    require(len(reports) == 150 and len(names) == 100 and
            sha("".join(s+"\n" for s in sorted(reports)).encode()) == AXIOMS, "Axiom reports")
    require(next(lines, "") == "Compiled 56 new and 1186 prior modules with 0 prior objects",
            "Incorrect summary")
    kernel = check.HERE / "checks" / "Kernel.lean"
    require(next(lines, "") == "Kernel SHA256 " + sha(kernel.read_bytes()), "Kernel source")
    skip, progress = [], []
    for line in lines:
        if line.startswith("Excluded runtime declaration "):
            skip.append(line[len("Excluded runtime declaration "):])
        elif line.startswith("Loaded "):
            progress.append(line)
        else:
            require(line == "Research modules 1242, distinct constants 16384, unsafe or partial entries 9",
                    "Replay counts")
            break
    else:
        raise ValueError("Missing replay")
    require(len(skip) == len(RUNTIME) and set(skip) == RUNTIME, "Runtime exclusions")
    require(progress == [f"Loaded {m} modules" for m in range(200, 1243, 200)], "Replay progress")
    duplicate = re.fullmatch(r"Duplicate theorem entries with matching types (154|155)", next(lines, ""))
    require(duplicate, "Inspect repeat count outside the observed values")
    require(list(lines) == ["Kernel constants present after replay 16375",
                            "PASS joint kernel replay over Mathlib"], "Replay tail")
    print("PASS 1242 modules compiled from source, 0 research objects reused")
    print(f"PASS {duplicate[1]} repeated theorem entries with matching types")
    print("PASS 150 axiom reports for 100 names, 16375 logical constants in replay")


def controls(path):
    raw = path.read_text()
    lines = iter(raw.splitlines())
    for name, old, new, title in negative.CASES:
        s = (check.HERE / "lean" / (name+".lean")).read_text()
        require(s.count(old) == 1, name)
        require(next(lines, "") == "ACCEPT "+name+" "+sha(s.encode()), name)
        bad = sha(s.replace(old, new).encode())
        require(next(lines, "") == "REJECT "+name+" "+bad+" "+title, title)
        diag = next(lines, "")
        require(diag.startswith("   "+name+".lean:"+negative.EXPECTED[name]), name+" diagnostic")
    require(list(lines) == ["PASS six clean controls and six rejected mutations"], "Control log")
    require(sha(raw.encode()) == "f8106b0932d8ad066d983a2b9206b3a630c3a93584eb905554ada81ebea4feac",
            "Unexpected diagnostic text")
    print("PASS six matched baselines and six rejected mutations")


def prefix(work):
    cmd, env = check.config(work.resolve(), check.sources()[1], log=False)
    out = check.run(cmd+["checks/Prefix.lean"], env, check.HERE)
    ns = "EMKG.Full.Geometry.Charged.Jets.Cauchy.Reader."
    expected = [f"'{ns}{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in ("read_both", "square_grid", "large_ratio",
                          "transverse_case", "magnetic_case", "gauss_on_cells")]
    require(" ".join(out.split()) == " ".join(expected), "Reader axiom reports")
    print(out, end="")
    print("PASS both initializations, prefix uniqueness, unbounded ratio sequence and affine Gauss bound")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("log", type=Path)
    ap.add_argument("controls", type=Path)
    ap.add_argument("--prefix-work", type=Path, help="compile checks/Prefix.lean using this trusted build")
    args = ap.parse_args()
    inspect(args.log)
    controls(args.controls)
    if args.prefix_work:
        prefix(args.prefix_work)
