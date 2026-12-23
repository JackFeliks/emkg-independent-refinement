"""Stage the finite-grid calculation from pinned files, with no network calls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REVISION = "078e57e0570660c1ece26d6341f2818a2ad586cc"
TREE = "b87500f65e3cfd14015936efa484b23ea8370550"
MANIFEST = "79b23300908bba4fe9954c705ffc7613dd518060bdc5391d37213fe393afb62e"
B_DATA = "b21a18476f0067a5eb01a89ce92a908502753d5edcb9de3447cc5d6519da0118"
STAGED = ("run.py", "anchor.cpp", "outer.cpp", "qclip.hpp", "qsystem.cpp",
          "qsystem.hpp", "exact_matrix.py", "check.py")
# Number of steps through the original stop and SHA-256 of concatenated
# (input hash, incoming radius hash) pairs, decoded from hexadecimal.
PREFIX = {
    (32, 1): (1, "cf6f42ad2febb5d5ef00e52df7baa114202c2477ddc327b9a6278a069d010059"),
    (32, 4): (3, "fd983460d83bd8c959af42a718cb9f8ad3d9e3a8e3a3277440e10900b9eaac03"),
    (64, 4): (1, "91a5cf20948748cd648fae8939cb81ead40b3ae7ac089fd680589c38f75be4d3"),
    (128, 4): (1, "44c4d364dbba62eb83225f90819ce74099a207d3f9be8e5e9fc934d0af5b35a0"),
    (256, 16): (11, "da174e7bebbbdf99f36e49e03334d7c1bc64f405ec49ff548cd8c11ee8b135b9"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def match_prefix(case, pairs):
    stop, expected = PREFIX[case]
    require(len(pairs) == stop, (case, "stop"))
    data = b"".join(bytes.fromhex(value) for pair in pairs for value in pair)
    require(digest(data) == expected, (case, "input or incoming radius changed"))


def check_history(payload):
    require(digest(payload) == B_DATA, "paper B record")
    rows = json.loads(payload)
    expected = set(PREFIX) | {(128, 32), (256, 32)}
    require(len(rows) == len(expected), "number of earlier runs")
    for row in rows:
        case = (row["L"], row["N0"])
        expected.remove(case)
        require(row["T"] == "1/25" and row["seed"] == "projected", case)
        steps = row["attempts"][0]["steps"]
        if case in PREFIX:
            require((row["status"], row["reason"]) == ("undecided", "uniqueness"), case)
            require(steps[-1]["isolation"]["status"] == "undecided", case)
            match_prefix(case, [(s["isolation"]["input_hash"], s["isolation"]["old_hash"])
                                for s in steps])
        else:
            require(row["status"] == "certified" and row["accepted"] == 32, case)
    print("PASS paper B, 2 certified, 5 undecided, 17 input and radius pairs")


def read_pin(root):
    def git(*args):
        return subprocess.check_output(
            ["git", "--no-replace-objects", "-C", str(root), *args],
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"})
    require(git("rev-parse", "HEAD").decode().strip() == REVISION, "wrong commit")
    require(git("rev-parse", "HEAD:computational").decode().strip() == TREE,
            "wrong computational tree")

    def read(name):
        # Read committed bytes only. Worktree changes do not enter the run.
        return git("cat-file", "blob", REVISION + ":" + name)
    check_history(read("computational/solver/results/uniqueness.json"))
    return read


def materialize(files, root, export=False):
    root.mkdir(mode=0o700, exist_ok=False)
    for name, data in files.items():
        dest = root / (export_name(name) if export else name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        require(dest.read_bytes() == data, name)


def export_name(name):
    # This upstream index is a build input for four files. Its other entries
    # refer to the full earlier repository, outside the subset copied here.
    return name.replace("/SHA256SUMS", "/upstream-index.sha256")


def stage_sources(pin, sources):
    raw = (HERE / "pinned.sha256").read_bytes()
    require(digest(raw) == MANIFEST, "changed list of upstream sources")
    read = read_pin(pin) if pin else lambda name: (sources / export_name(name)).read_bytes()
    files = {}
    for line in raw.decode("ascii").splitlines():
        sha, name = line.split()
        files[name] = read(name)
        require(digest(files[name]) == sha, name)
    require(len(files) == 25, "missing sources")
    print("PASS 25 upstream inputs", REVISION, TREE)
    return files


def calculate(files, run):
    require(sys.byteorder == "little" and sys.version_info >= (3, 10), "target platform")
    require(__debug__, "enable Python assertions")
    for name in STAGED:
        files[name] = (HERE / name).read_bytes()
    materialize(files, run)
    for name in ("data", "logs", "tmp"):
        (run / name).mkdir()
    env = os.environ.copy()
    for name in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS",
                 "MKL_NUM_THREADS", "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        env[name] = "1"
    env.update(TMPDIR=str(run / "tmp"), CLANG_MODULE_CACHE_PATH=str(run / "tmp" / "modules"))
    compiler = env.get("CXX", "clang++")
    python = [sys.executable, "-I", "-B", "-u"]

    def execute(args):
        subprocess.run(args, cwd=run, env=env, check=True)

    execute(python + ["-c", "import numpy,platform; print(platform.platform(),"
                      "platform.python_version(),numpy.__version__)"])
    execute([compiler, "--version"])
    execute(python + ["computational/solver/build.py"])
    execute([compiler, "-Icomputational/solver", "-O3", "-Wall", "-Wextra", "-Werror",
             "-fPIC", "-shared", "-std=c++17", "-ffp-contract=off", "-fno-fast-math",
             "outer.cpp", "anchor.cpp", "qsystem.cpp", "-o", "check_lib.so"])
    execute(python + ["run.py"])
    for case, (stop, _) in PREFIX.items():
        L, N = case
        record = json.loads((run / "logs" / f"path-{L}-{N}.json").read_bytes())
        match_prefix(case, [(s["X"], s["old"]) for s in record["steps"][:stop]])
    print("PASS 17 input and radius pairs in the new paths")
    execute(python + ["check.py"])
    print("PASS finite replay, 5 paths, 29 steps")


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--pin", type=Path, help="local checkout at the stated commit")
    source.add_argument("--sources", type=Path, help="verified source subset made with --export")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--run", type=Path, help="new directory for build and results")
    action.add_argument("--export", type=Path, help="new directory for the 25 pinned inputs")
    args = parser.parse_args()
    files = stage_sources(args.pin, args.sources)
    if args.export:
        materialize(files, args.export.resolve(), export=True)
        print("PASS source export")
    if args.run:
        calculate(files, args.run.resolve())


if __name__ == "__main__":
    main()
