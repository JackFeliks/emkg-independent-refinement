"""Compile and replay the direct EMKG source closure."""
import argparse
import concurrent.futures as futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
FROZEN = "1cb2b73e8dcb320385719392b7784a829891385f9ad4625928905a6a928a8531"
COMMIT = "68218e876d2a38b1985b8590fff244a83c321783"
FLAGS = ["--trust=0", "-DwarningAsError=true"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dependencies(sources, roots, permitted):
    """Reconstruct exactly the research import closure for this phase."""
    deps = {}
    pending = set(roots)
    while pending:
        name = pending.pop()
        text = sources[name].decode('utf-8')
        require(not re.search(r'\b(sorry|sorryAx|admit|native_decide)\b|^\s*(unsafe|axiom)\s',
                              text, re.M), 'Review required in ' + name)
        deps[name] = set(re.findall(r'^import\s+(\w+)', text, re.M)) & permitted
        pending.update(deps[name] - deps.keys())
    return deps


def sources():
    table = (HERE / 'modules.tsv').read_bytes()
    require(sha(table) == "7a6f225aea44bcae512c3b00603680fa2569dbbf0062dea828cdf1cf82fca2f2", "Unexpected module index")
    src, new = {}, set()
    for row in table.decode().splitlines():
        name, group, digest = row.split("\t")
        require(name.isidentifier() and name not in src and group in ("base", "regular"), name)
        file = HERE / "lean" / (name + ".lean")
        require(not file.is_symlink() and file.is_file(), name)
        src[name] = file.read_bytes()
        require(sha(src[name]) == digest, "Source mismatch " + name)
        if group == "regular":
            new.add(name)
    require(set(p.stem for p in (HERE/"lean").glob("*.lean")) == set(src), "Unindexed source")
    deps = dependencies(src, {"RegularAudit"}, set(src))
    require(len(new) == 56 and len(deps) == 1242 and deps.keys() == src.keys(), "Import closure")
    for name in src:
        imports = set(re.findall(r"^import\s+(\w+)", src[name].decode(), re.M))
        require(imports - src.keys() <= {"Mathlib"}, "Unpinned import in " + name)
    lock = (HERE / "lake-manifest.json").read_bytes()
    require(sha(lock) == "97f9030933d1d9e31c71bf945043f36426a86ee6ee8e450486b4121dba2134aa", "Dependency lock")
    pins = json.loads(lock)["packages"]
    require(len(pins) == 9 and all(re.fullmatch("[0-9a-f]{40}", p["rev"]) for p in pins), "Pins")
    require((HERE/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.31.0", "Toolchain")
    require(sha((HERE/"lakefile.toml").read_bytes()) == "faee6a36ddd4b782ad5113cb41648b26dbd6bbe97fabed2bc8d393bede49416e", "Lake config")
    require(sha((HERE/"checks/Kernel.lean").read_bytes()) == "158f8446a06f2b07eef554429ef30d6200bc8108f0604db7d32dcc0dd52bedf5", "Replay script")
    return src, pins, new, deps


def config(work, pins, log=True):
    lean = os.environ.get("EMKG_LEAN", "lean")
    lean = Path(shutil.which(lean) or lean).absolute()
    version = subprocess.check_output([lean, "--version"], cwd=work, text=True).strip()
    require("version 4.31.0," in version and COMMIT in version, "Compiler mismatch")
    if log:
        print("Prior SHA256", FROZEN)
        print(version, *FLAGS)
    env = os.environ.copy()
    libs = [work / "new", work / "base"]
    for p in pins:
        path = Path(env["EMKG_LAKE_PACKAGES"]).resolve() / p["name"]
        rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        require(rev == p["rev"], "Wrong revision of " + p["name"])
        if log:
            print("Dependency", p["name"], rev)
        libs.append(path / ".lake/build/lib/lean")
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    return [str(lean), *FLAGS], env


def run(cmd, env, cwd):
    proc = subprocess.run(cmd, env=env, cwd=cwd, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    require(not proc.returncode and not re.search(r"sorryAx|error:|warning:", proc.stdout),
            str(cmd[-1]) + "\n" + proc.stdout[:2500])
    return proc.stdout


def build(work):
    work.mkdir(parents=True, exist_ok=True)
    require(not any(work.iterdir()), "Use an empty build folder")
    src, pins, new, deps = sources()
    cmd, env = config(work, pins)
    base, out = work / "base", work / "new"
    base.mkdir()
    out.mkdir()
    done = set()
    def compile_one(n):
        d = out if n in new else base
        path = d / (n+".lean")
        path.write_bytes(src[n])
        result = run(cmd+["-o", n+".olean", path.name], env, d)
        reports = []
        if n in new:
            names = re.findall(r"^#print axioms (\S+)", src[n].decode(), re.M)
            result = result.replace("does not depend on any axioms", "depends on axioms: []")
            blocks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result, re.S)
            require(len(names) == len(blocks) and (names or n != "RegularAudit"), "Axiom checks missing in " + n)
            for request, (name, raw) in zip(names, blocks):
                ax = {a.strip() for a in raw.split(",") if a.strip()}
                require((name == request or name.endswith("."+request)) and ax <= ALLOWED, name)
                reports.append("AXIOMS "+name+" ["+", ".join(sorted(ax))+"]")
        return reports

    jobs = max(1, int(os.environ.get("EMKG_JOBS", "2")))
    todo = set(deps)
    pending = {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while todo or pending:
            ready = sorted(n for n in todo if deps[n] <= done)
            for n in ready[:jobs-len(pending)]:
                pending[pool.submit(compile_one, n)] = n
                todo.remove(n)
            require(pending, "Dependency cycle")
            for job in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                n = pending.pop(job)
                reports = job.result()
                print("PASS", n, sha(src[n]))
                for line in reports:
                    print(line)
                done.add(n)
    print("Compiled", len(new), "new and", len(done)-len(new),
          "prior modules with 0 prior objects", flush=True)
    (work / "modules").write_text("".join(n+"\n" for n in sorted(deps)))


def replay(work):
    src, pins, new, deps = sources()
    cmd, env = config(work, pins, log=False)
    require((work / "modules").read_text().splitlines() == sorted(deps), "Wrong closure")
    for n in deps:
        d = work / ("new" if n in new else "base")
        require((d/(n+".lean")).read_bytes() == src[n], n)
    kernel = HERE / "checks" / "Kernel.lean"
    print("Kernel SHA256", sha(kernel.read_bytes()), flush=True)
    log = run(cmd + ["--run", str(kernel), "modules"], env, work)
    require(log.rstrip().endswith("PASS joint kernel replay over Mathlib"), "Missing kernel check")
    print(log, end="")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work", type=Path)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--replay-only", action="store_true")
    mode.add_argument("--offline", action="store_true")
    args = ap.parse_args()
    if args.offline:
        src, pins, new, deps = sources()
        print(f"PASS {len(src)} source digests, RegularAudit closure, {len(new)} regular modules, {len(pins)} dependency pins")
    else:
        if not args.work:
            ap.error("supply --work DIRECTORY for a Lean run")
        folder = args.work.resolve()
        if not args.replay_only:
            build(folder)
        replay(folder)
