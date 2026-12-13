# Reproducing the checks

Use a fresh checkout or unpack the source ZIP. Run from the directory containing [check.py](check.py) in a POSIX shell with Git and Python 3.9 or later. No third-party Python packages are needed. Save the commit or an independently obtained archive digest before starting.

## 1. Check the source tree offline

```sh
shasum -a 256 -c SHA256SUMS
python3 -B check.py --offline
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` also works. Expect all listed files to match and the following summary.

```text
PASS 1242 source digests, RegularAudit closure, 56 regular modules, 9 dependency pins
```

This stage verifies the index, included research bytes, imports, lockfile, toolchain declaration and replay script. It does not execute Lean. An enclosed checksum file can detect inconsistencies but cannot authenticate its own origin.

## 2. Provision the external environment

Use the release build of Lean 4.31.0 at commit `68218e876d2a38b1985b8590fff244a83c321783`. The nine exact package revisions are the `rev` fields of [lake-manifest.json](lake-manifest.json), including Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`. Leave the lockfile unchanged.

If these packages and their required compiled libraries are already available, set `EMKG_LEAN` to the absolute path of the compiler binary and `EMKG_LAKE_PACKAGES` to the directory containing the nine Git checkouts. The script runs Lean outside the project, so a toolchain-selecting wrapper may pick a different compiler.

For a new environment with elan installed, the suggested bootstrap uses network access and upstream caches.

```sh
elan toolchain install leanprover/lean4:v4.31.0
lake exe cache get
export EMKG_LEAN="$(lean --print-prefix)/bin/lean"
export EMKG_LAKE_PACKAGES="$PWD/.lake/packages"
python3 -B check.py --offline
```

To compile Mathlib from source, substitute `lake build Mathlib` for the cache command. Inspect the checkouts for local changes. The checker verifies the compiler version and Git revision of each dependency. It trusts the installed external libraries. The recorded run used prebuilt dependencies. A fresh network installation on a second machine remains untested.

## 3. Run Lean and the controls

Use a new empty build location outside the checkout. Lower `EMKG_JOBS` to 1 if memory is tight. Keep the same shell for the commands below.

```sh
export EMKG_JOBS=2
run=$(mktemp -d) && printf '%s\n' "$run"
python3 -Bu check.py --work "$run/build" > "$run/build.txt" &&
python3 -Bu negative.py --work "$run/build" > "$run/controls.txt" &&
python3 -B audit.py "$run/build.txt" "$run/controls.txt" --prefix-work "$run/build"
```

The first command using `check.py` compiles the entire research closure into `base` and `new` under the empty work directory and replays the declarations together. The log grows as modules finish. The next command recompiles six unchanged modules and challenges one proof in each with an isolated edit. The last command checks the two logs and uses Lean to compile [the reader checks](checks/Prefix.lean). Expect these summaries, with six separate reader axiom reports before the last line.

```text
PASS 1242 modules compiled from source, 0 research objects reused
PASS 154 repeated theorem entries with matching types
PASS 150 axiom reports for 100 names, 16375 logical constants in replay
PASS six matched baselines and six rejected mutations
PASS both initializations, prefix uniqueness, unbounded ratio sequence and affine Gauss bound
```

The repeat count may also be 155. [The record](VERIFICATION.md) describes the observed variation and an optional kernel check for all overwritten proofs. If a stage fails, keep the first diagnostic and inspect the failed step. Start any fresh compilation in a new directory. Report variations in the environment or the expected diagnostics before adjusting an assertion.

## 4. Inspect the evidence

Read the final lines of the build log and the six diagnostic sites. [The verification record](VERIFICATION.md) explains the exclusions and repeated theorem entries. On a completed build you trust, repeat only kernel replay with

```sh
python3 -Bu check.py --replay-only --work "$run/build"
```

This checks the research source copies and uses the existing compiled objects. For a log-only check, omit `--prefix-work`. The [regression tests](tests/test_audit.py) also modify copies of the logs in memory.

```sh
python3 -B audit.py "$run/build.txt" "$run/controls.txt"
python3 -B tests/test_audit.py "$run/build.txt" "$run/controls.txt"
```

The tests should accept both original transcripts and reject 29 altered build records and 12 altered control records. A transcript check cannot establish which process produced the logs. For a reproduction report, include the platform, exact revision, dependency cache use, commands, results and any omitted stages. See [the reporting guide](CONTRIBUTING.md).
