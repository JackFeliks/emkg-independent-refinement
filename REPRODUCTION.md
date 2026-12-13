# Reproducing both papers

Start in a clean checkout or an unpacked source ZIP. Run each block from the repository root in a POSIX shell. Use a fresh directory for each build. Keep outputs outside the source tree. No GitHub account or unpublished project directory is required.

| Goal | Entry point | What success means |
|---|---|---|
| Inspect both papers without installing Lean | `python3 -B reproduce.py` | File digests, evidence locations, archived proof reports and selected numerical records agree |
| Typeset both articles | `python3 -B papers/rebuild.py` | Each rebuilt PDF matches the supplied bytes with the reference TeX environment |
| Compile and check Paper A | [Proof build](#proof-build) | Lean checks the 1,242 research modules, replays the declarations and rejects six altered proofs |
| Check the additional proofs in Paper B | [Further proofs](#further-proofs) | Joint replay includes the two conditional validation modules. The multiplicity proof compiles separately |
| Test the reduced solver | `python3 -B computational/replay.py small` | Regression tests and seven isolation trials agree with the recorded outcomes |
| Recompute all reported numerical cases | `python3 -B computational/replay.py full` | Reference outputs, split runs and the full set of 21 numerical result files agree under the comparisons below |

## Inspect the records

Use Python 3.9 or later with its standard library. The command below uses no network, solver, external Python package or Lean installation.

```sh
python3 -B reproduce.py
```

The check covers [SHA256SUMS](SHA256SUMS), [the 160 evidence locations](verification/claims.md), both recorded mathematical builds, tests on altered transcripts, the computational manifest and the stored bounds and consecutive input/output hashes in the three principal cases. It also checks the five undecided isolation trials and eight paired comparisons. These checks test consistency. They cannot establish that the estimates, arithmetic or proofs are valid. A checksum distributed with the files cannot authenticate its own origin.

To build the articles see [papers/README.md](papers/README.md). Both [PDF digests](papers/PDF.sha256) refer to the named files under `papers/`. A TeX package or font change can alter the output bytes. Inspect any difference.

## Proof build

First follow [REPRODUCE.md §§1–2](REPRODUCE.md) for Lean 4.31.0 and the nine pinned dependency checkouts. Export `EMKG_LEAN` and `EMKG_LAKE_PACKAGES` as instructed. The reference build uses already compiled external libraries. It compiles the research modules in an empty directory, with no inherited research objects.

```sh
set -e
export EMKG_JOBS=2
run=$(mktemp -d)
printf '%s\n' "$run"
python3 -Bu check.py --work "$run/build" > "$run/build.txt"
python3 -Bu negative.py --work "$run/build" > "$run/controls.txt"
python3 -B audit.py "$run/build.txt" "$run/controls.txt" --prefix-work "$run/build"
```

Look for 1,242 modules, 16,375 logical constants, 150 axiom reports, six failed mutations and the reader checks. See [VERIFICATION.md](VERIFICATION.md) for the repeated theorem entries and exclusions. For a build comparison use [the two recorded runs](verification/README.md).

## Further proofs

In the same shell, retain the work directory and exported variables from the proof build.

```sh
export EMKG_A_BUILD="$run/build"
python3 -Bu computational/replay.py proof
```

The driver checks the 1,244 input records, builds [23 additional modules](computational/lean-additions/order) and runs the joint replay over the 1,242 modules of A plus [Validation](computational/lean-additions/Validation.lean) and [Isolation](computational/lean-additions/Isolation.lean). Expect 16,396 logical constants after exclusions, three rejected changes and `PASS proof`. The other 21 modules form a separate argument about multiple roots. The proof assumes the stated bounds and encodings. The floating-point computations require separate checks.

## Numerical replay

Use the [computational instructions](computational/README.md) for exact versions and compiler requirements. The reference platform uses macOS on Apple silicon, Python 3.12.16, NumPy 2.3.5, Apple clang 21, C++17 and Accelerate. Bash and standard POSIX tools are required for the full run. Avoid fast math and floating-point contraction. Allow several GiB of free RAM and free disk space for temporary files. The driver prints the work directory and preserves it for inspection.

Choose a mode. Each command uses its own scratch directory. The last command includes the smaller calculations.

```sh
python3 -Bu computational/replay.py small
python3 -Bu computational/replay.py large
python3 -Bu computational/replay.py full
```

- **Small** reruns the controls and 16 tests, then checks two successful and five undecided sector-wide isolation trials.
- **Large** repeats the 8,192-site, eight-step calculation and compares with the stored split calculation. It checks the unfiltered path, the enclosure links and all seven observation allowances. No sector-wide exclusion follows.
- **Full** regenerates the 37 unfiltered cases, including 83 raw files checked by digest, and the numerical reference. It starts with an empty solver results directory in the temporary copy. It runs the benchmarks, controls, failed trials, split calculations and wide calculation. Expect 21 `MATCH` lines and `PASS full`.

The [reference comparison](computational/EMKG-independent-test/compare.py) omits band solver timings. The [solver comparison](computational/solver/compare_replay.py) skips elapsed times and peak memory, compares numerical arrays rather than ZIP container bytes and checks each split record against its own prefix digest. Missing historical floor fields have the documented zero default. The recorded execution costs remain observations from one machine. Exact agreement on another hardware or library configuration is untested.

## Source lineage

The immediate proof ancestor is `31ed91ce907858c36e4a1f4197482e5f7745505f`. Its README is preserved as [PROOF.md](PROOF.md) and its manifest as [proof-31ed91ce9078.sha256](verification/proof-31ed91ce9078.sha256). The other 1,264 files retain their original paths and bytes. Use [the current manifest](SHA256SUMS) at the root of this edition. The solver and the article sources remain separate from the proof module count.

When reporting a discrepancy, retain the first error, the precise inputs, the platform, any reused external objects and the revision. See [CONTRIBUTING.md](CONTRIBUTING.md).
