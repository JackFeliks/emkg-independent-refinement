# Computational supplement

**Jacek Feliks**

*Validated Branch Selection and A Posteriori Certification for Implicit Hamiltonian EMKG Evolution*

Research snapshot of 13 December 2026 · [Read Paper B](../papers/Feliks-EMKG-B-Validated-Branch-Selection-and-A-Posteriori-Certification-v2.pdf) · [Evidence by claim](../verification/claims.md#paper-b)

## What this directory contains

- `solver/` contains the solver sources, 16 regression tests, all 21 result files and selected original logs. See Table 6 in the paper. All numerical record names in that table are relative to `solver/results/`. The restart and plain columns in Table 5 give observed discrepancies with the spectral reference. No bound on continuum error follows.
- `EMKG-independent-test/` contains the unfiltered evolution, Hamiltonian, reduction, constraints, reference calculation, controls, homogeneous roots and comparison scripts. Its SHA-256 list is restricted to the included subset of the original directory. Large raw state files and the dense reference history are regenerated on demand. `STATES.sha256` gives all 83 expected state, derivative and iteration file hashes.
- `EMKG-branch/numerics/` contains the original exact dyadic test and the earlier seven-slot record. The solver imports this code directly. The standalone archive-reader command at the end of `guard.py` expects two earlier raw state ZIPs, unnecessary for all driver modes and omitted here.
- `lean-additions/` contains Validation and Isolation, the separate branch proof with its needed additional modules, the replay harness and the original proof mutation test. The 1,242 inherited modules and their toolchain pins are in the [repository root](../REPRODUCE.md).
- `replay.py`, `lean-additions/lean.sh`, `lean-additions/order` and the top-level checksum file are packaging aids. The solver and original scientific records have unchanged bytes. No executable, precompiled object, resource cache or external library is bundled.

## Numerical replay

From the repository root, enter `computational/` before running the commands below. The enclosed manifest checks consistency only. The driver requires Python 3 and creates fresh output below the system temporary directory, whose path it prints. Keep that directory for diagnostics. Nothing is installed and the driver makes no network requests.

```sh
python3 -B replay.py verify
python3 -B replay.py small
```

Except for `verify` and `proof`, use Python with NumPy, a C++17 compiler (default clang++, override with `CXX`) and an LP64 BLAS/LAPACK implementation. The recorded environment was macOS 26.6.2 arm64, Apple clang 21, Accelerate, Python 3.12.16 and NumPy 2.3.5. Bash and standard POSIX tools are used by the matrix and proof scripts. The driver limits numerical library thread counts to one. The alternative Linux link flags are untested. Do not enable fast math, flushing to zero or operation contraction. The numerical assumptions and limits of interval validation are in §§5.1–5.3 of the paper. The exact replay comparisons assume the same floating-point implementation. Record any differences before considering weaker comparisons.

Choose one mode per invocation. Each computational mode starts by compiling the original sources. Each uses the homogeneous tests, the 30-interval branch calculation, oscillator controls and regression suite. The matrix and full modes also generate the unfiltered reference tree before running the comparisons.

| Mode | Additional work and expected checks |
|---|---|
| `verify` | Manifest check only, standard library. |
| `quick` | Base tests with archived inputs for matrix and restart checks. Compare `homogeneous.json` and `continuation.json`. |
| `small` | Also rerun all seven cases in `uniqueness.py`. Expect complete accepted-root isolation at 128/32 and 256/32, and five undecided cases. |
| `large` | Keep the archived 8192/8 JSON and NPZ outside the new output directory. Regenerate the unfiltered 8192/8 path, then run `certify.py 8192 8 --wide --progress`, saving new arrays. Audit all eight links, each of the seven observation allowances and the terminal arrays against the archived split run. Expect local enclosures along one admissible path. Exclusion throughout the jump budget was not obtained. |
| `matrix` | Regenerate 37 baseline cases, the separate spectral reference, controls, all benchmark modes and the matched-step comparisons. Check raw hashes and all archived comparison columns except time and memory. |
| `full` | Start without copied solver results. Regenerate the matrix, the seven cases, the additional spatial and failed-window trials, both split tests and the large run. Compare all solver result files. |
| `proof` | Separate Lean replay described below. No numerical trials. |

Expect several GiB of free RAM for the larger computations. The single wide 8192/8 pass took about 443 seconds in the archived run and reached about 2.8 GiB reported peak memory. The matrix and full modes are substantially longer. The driver retains replay directories, including failed attempts. Allow additional space for generated data. `solver/compare_replay.py` drops timing and memory keys, checks prefix digests against the corresponding run, permits the recorded default floor convention, and compares array contents. A minus sign or low-bit difference can change a decision near a threshold. Inspect numerical failures rather than accepting a new reference solely because a program terminates.

## Lean replay

First follow the [proof instructions](../REPRODUCE.md) in the repository root. Complete the 1,242-module check with Lean 4.31.0 and the pinned external packages. Keep its absolute `EMKG_LEAN` and `EMKG_LAKE_PACKAGES` environment variables and the shell variable `run` used there. From `computational/`, execute

```sh
export EMKG_A_BUILD="$run/build"
python3 -B replay.py proof
```

The build directory must contain `base` and `new` with both the source copies and their trusted compiled objects. The driver checks source hashes against the original 1,244 input records, compiles all 23 additional modules in `order` with trust level zero and warnings as errors, and replays *only* the inherited 1,242 plus Validation and Isolation in the original combined kernel harness. The 21 modules for diagonal multiplicity compile separately and are outside that count. The combined replay should report 16,396 logical constants after ten runtime exclusions. The final stage checks three expected proof failures.

The recorded staged replay in the paper had 155 repeated theorem entries with matching types. A clean rebuild of the inherited modules had 154 repeats. The generated theorem EMKG.Full.Geometry.Charged.Jets.rate.eq_1 occurred in one module of that build and two in the staged build. Both inherited builds retained the same names, types, universe parameters and available value expressions. See the [verification record](../VERIFICATION.md). The driver reports repeats without hard-coding either count. Investigate any other count or change in the retained declarations. The historical object hashes are provided for provenance. A different valid local build need not give byte-identical objects.

The Lean proofs are conditional and contain no executable proof of the interval arithmetic or of the reduced-to-full chart identification. The claimed finite-grid results are calculations for a 22-field reduction. Passing the suite does not establish a general convergence theorem for the solver or a bound on continuum error.

## Verification scope and terms

The records in [solver/results](solver/results/) are the original numerical evidence. For an independent check, run the indicated mode in a fresh checkout and keep the printed directory and output. A full numerical run must end with 21 matching files and `PASS full`. See [the reproduction guide](../REPRODUCTION.md) for what each comparison excludes. Cross-platform replication remains open.

Original code © 2026 Jacek Feliks, MIT license in `LICENSE`. The retained notice in `lean-additions/LICENSE-harfe.txt` also applies to the relevant third-party work. Original mathematical notes are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). These terms do not assign a license to the manuscript or the numerical data. External tools and libraries keep their own terms.
