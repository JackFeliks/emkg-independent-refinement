# A Lean 4 solver for the 22-field EMKG reduction

This research software supplements the numerical experiment in Paper B. It keeps the published papers, original Python and C++ programs, and their evidence unchanged. The solver advances 22 periodic fields depending on one spatial coordinate in the z-even reduction. It uses a Newton iteration, a banded linear solve and tests on the rounded endpoints. The executable runs without Python, C++ reference programs, LAPACK or Mathlib. The proof checks and regression tests have separate dependencies.

## Run the examples

Use Lean and leanc 4.31.0, their C toolchain and a POSIX shell. Use a disposable copy so the build and outputs stay outside the repository inventory. The examples below were tested on macOS with Apple silicon. Run the following in a fresh shell from the repository root. A nonzero exit stops this batch. If a command fails, inspect the output files and stderr before interpreting any earlier records.

```sh
set -eu
work=$(mktemp -d)
cp -R supplements/lean-solver "$work/solver"
cd "$work/solver"
sh build.sh
build/emkg-run stop 8 32 --path guarded.npy > guarded.json
build/emkg-run validate 8 32 --path intervals.npy > intervals.jsonl
tail -n 1 intervals.jsonl
python3 -IB checks/smoke.py
python3 -IB checks/boundaries.py
```

The two test scripts need Python 3 and NumPy installed in that Python environment. Run them with assertions enabled. The two examples start with eight spatial sites, use 32 steps and the default final time 1/25. Read the exit status and the final record. Use fresh output names on each run. For these examples, .npy state files use the canonical NumPy v1.0 header, little-endian binary64 values in C order and shape (L, 22) per state. Paths add a leading state-count dimension. Other suffixes select raw binary data without a header. The stop and validate examples write diagnostic JSON or JSON Lines to standard output. JSON is not the state input format.

* In `stop`, expect `numerical` and 32 completed steps. An accepted floating-point proposal is a numerical result. A rejected first proposal leaves a seed-only path. An invalid starting state has an empty path. A failure during stepping can leave a shorter path. Inspect the final status and step count even when a path exists. Finite input that overflows the domain calculation is reported as `domain overflow`, distinct from `x_nonfinite` for nonfinite input. The older Python driver grouped both under `x_nonfinite`.
* In `validate`, expect `included` and 32 completed steps. This separate mode propagates interval bounds from the projected profile. With `--input` it instead treats the supplied binary64 state as exact. An `unresolved` record leaves the question open. The trajectory contains centres only. Bounds are in the JSON Lines records. An `included` result alone proves neither the discrete inclusion for the intended real field nor an error bound for the continuous equations. See the [interval estimates and assumptions](notes/enclose.md).

For a separate input check, run the following in the same disposable copy.

```sh
build/emkg-run seed 8 32 --out seed.npy
build/emkg-run validate 8 32 --input seed.npy --path from-input.npy > from-input.jsonl
tail -n 1 from-input.jsonl
```

Expect `included`, 32 steps, `seed` equal to `binary64` and 176 zeros in `incoming`. The boundary tests also distinguish the rejection of a first proposal from the rejection of an invalid starting state.

To exercise the larger numerical example, run `build/emkg-run stop 8192 8 --path large.npy > large.json` in the same disposable copy. It should report eight numerical steps. This command makes no interval or global uniqueness claim. Floating-point trajectories can differ across platforms and implementations.

The shipped checks do not include an independent implementation of the equations or the separate Python/C++ comparison environment. Use the smoke command above without the optional developer argument `reference`. The numerical and interval implementations share the field graph.

## What Lean proves about this code

[Result.certified](proofs/TraceReal.lean) applies to a guarded [solver result](EMKG/Solver.lean), as in `stop` or `retry`. For the returned step count it proves the existence of a sequence from the seed to the returned state with each state the same size as the seed and with the step denominator of the last trial. Each edge passes the executable checks, including a finite floating-point residual norm at most the finite tolerance. A real inequality holds for the jump computed from seven integer maxima. A zero-step prefix is possible. The theorem does not identify this witness with an exported file, ensure termination, or require acceptance of the requested number of steps. It does not cover the separate [validation loop](EMKG/Validate.lean). The jump theorem uses the integers returned by the maxima calculation. It does not show that every maximum is assembled from the intended coordinates. The floating-point residual comparison concerns the operations as implemented. There is no general proof here equating them with real arithmetic or proving the compiler and native executable correct.

[Tube.certificate](proofs/TubeBridge.lean) turns successful arithmetic checks into a mathematical certificate **conditional on** the dimension and the stated residual, differentiability and derivative bounds for the chosen real field. [The step and chain results](proofs/Tube.lean) use such hypotheses. The end-to-end correspondence between the field implementation, interval bounds and the real Hamiltonian remains open. This includes the derivative graph, indexing, seed enclosures and the connection between file I/O and mathematical states. The code targets a reduced problem. It does not solve the full three-dimensional system.

## Check the proofs separately

Use the repository's REPRODUCE.md instructions for the pinned Lean compiler and nine clean dependency checkouts with their compiled modules. Set EMKG_LAKE_PACKAGES to the absolute path of that packages directory. The lockfile in checks/realpi matches the repository lockfile at the accompanying paper's release. From the disposable solver copy run

```sh
python3 -IB checks/realpi/check.py
python3 -IB checks/tracereal/check.py
python3 -IB checks/propagate/check.py
```

These scripts check the source modules and declared assumptions offline. Some deliberately modified statements must fail. The final status of each script must be successful. The package revisions and cleanliness are checked. The precompiled dependency objects and toolchain must be trusted or rebuilt.

## Internal errors

The native command-line entry point enables [exit on panic](EMKG/PanicPolicy.lean) using the pinned Lean runtime. Library callers are responsible for their own panic policy. In the disposable copy, run `python3 -IB checks/panic.py` to rebuild a separate, deliberately altered copy. The test forces an invalid band read and requires a nonzero exit, a matching error and no result. Discard partial files from any interrupted or failed run. In `stop` and `retry` the iteration cap is configurable. The unfiltered `baseline` and `double` modes retain the fixed cap of 18.
