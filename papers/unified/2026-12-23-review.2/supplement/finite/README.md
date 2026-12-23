# Accepted successors for five pairs of space and time resolutions

Jacek Feliks

This source supplement accompanies the subsection *Exclusion for five pairs of space and time resolutions*. It starts from the analytic sample for the 22-field reduction, uses fixed coordinates and stops at time 1/25. The step size is 1/(25 N). Each comparison holds the input fixed. A competitor must satisfy the exact midpoint equation, the chart conditions and the seven-slot increment budget.

## Reproduce the calculation

Use a little-endian machine with Python 3.10 or later, NumPy, a C++17 compiler and LP64 BLAS/LAPACK. The checked environment used macOS 26.6.2 arm64, Apple clang 21.0.0, Accelerate, Python 3.12.16 and NumPy 2.3.5. The Linux link flags inherited from the earlier project have no portability guarantee. The compiler defaults to `clang++` and can be selected with `CXX`. Install NumPy in the interpreter or its virtual environment. Isolated Python mode excludes the user site.

Run these commands from the directory containing this file. Check the local source manifest with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. Choose **one** source of the unchanged upstream files. Create a fresh working directory outside the release first.

~~~sh
work=$(mktemp -d "${TMPDIR:-/tmp}/emkg.XXXXXXXX")
~~~

* If the source subset is supplied in `inputs/`, use the following offline command.

```sh
python3 -I -B -u replay.py --sources inputs --run "$work/finite-output"
```

* Otherwise use an existing local clone of [the repository at the required revision](https://github.com/JackFeliks/emkg-independent-refinement/tree/078e57e0570660c1ece26d6341f2818a2ad586cc). Set `clone` to the absolute path of a local repository containing the pinned revision. The optional commands below register a worktree in the chosen repository. Use a writable disposable clone. The supplied offline calculation requires no Git checkout.

```sh
git -C "$clone" worktree add --detach "$work/finite-pin" 078e57e0570660c1ece26d6341f2818a2ad586cc
python3 -I -B -u replay.py --pin "$work/finite-pin" --run "$work/finite-output"
```

The output path must be new. Omitting `--run` performs only the input checks. To make a portable source subset in a new directory, run `python3 -I -B replay.py --pin "$work/finite-pin" --export "$work/inputs"`. This exports a fresh copy. To run it, pass `--sources "$work/inputs"` and choose a new output directory. The separate historical archive reader in `guard.py` needs earlier archives and is outside this replay. No existing results are used as solver inputs.

In checkout mode the script checks the full commit and the computational Git tree `b87500f65e3cfd14015936efa484b23ea8370550`. It reads committed blobs, so local changes cannot enter the calculation. It also checks the digest and first undecided steps in paper B's `computational/solver/results/uniqueness.json`. Both modes check the 25 selected upstream inputs against `pinned.sha256`. That list uses upstream paths. The export labels the original build input `EMKG-independent-test/SHA256SUMS` as `upstream-index.sha256` because only part of that earlier tree is needed. The replay restores its original name for the build.

The source subset can be checked without Git. Its identities are bound to the committed files by the 25 SHA-256 values. Only checkout mode also reads the historical record itself. Each mode compares the newly generated centers and incoming radii to all 17 available pairs of earlier input digests.

## Expected decisions

Require a zero exit status and the final line `PASS finite replay, 5 paths, 29 steps`. A successful solver run alone leaves the subsequent checks outstanding. The following entries are strict upper bounds over the complete paths. The earlier stop is numbered from one.

| Sites | Steps | Earlier stop | Local contraction | Increment | Final exclusion |
|---:|---:|---:|---:|---:|---:|
| 32 | 1 | 1 | 8.300e-9 | 0.647129 | 0.199869 |
| 32 | 4 | 3 | 0.339238 | 0.201611 | 0.487970 |
| 64 | 4 | 1 | 0.521764 | 0.201610 | 0.837201 |
| 128 | 4 | 1 | 0.740168 | 0.201609 | 0.847809 |
| 256 | 16 | 11 | 0.409741 | 0.053669 | 0.836489 |

The earlier test certified two other grids, 128 and 256 sites with 32 steps each. These are outside this run. Its five inconclusive exclusions remain in the cited revision. No second accepted root followed from those failed bounds.

## Inspect the evidence

* `run.py` obtains proposals and checks interval existence, the chart, the increment and the propagated component errors through the pinned solver. It uses a window inverse for the single-step case. For each of the other 28 steps, it checks the absolute derivative bound with positive integer weights on a 2⁻⁸⁰ grid, rounding nonnegative upper coefficients upward. The exact rational factor k/2 is applied separately.
* `outer.cpp` and `qclip.hpp` implement necessary restrictions on the accepted endpoint. The two physical xy slots enter their squared norms twice. The single-step case also uses `qsystem.cpp` and `qsystem.hpp` for seven configuration equations at a time. Both local expansions include the trial configuration in the derivative hull.
* `anchor.cpp` encloses the integrated Jacobian on sixteen cells and forms the secant comparison in the order I − A + A G. The initial two bounds exceed one. Ten distance updates after each of those rounds retain all candidates. Round three gives the strict test. A separate lower witness above 1.007 for the absolute derivative blocks every positive diagonal reweighting of the unpreconditioned maximum-norm test at the enclosed root.
* `check.py` checks the reported inequalities and path linkage. It uses the dyadic routines in `exact_matrix.py` to check every entry of all three comparison matrices, the integer weights and both ten-pass transitions. For each transition it propagates exact dyadic distances with no intermediate rounding. This verifies the matrix calculation given the stored integral enclosures. Running `python3 -IB exact_matrix.py anchored` inside the generated directory checks only the final round.
* The numerical control changes the binary64 value of the proposed qxx at site zero by one spacing. With the tested toolchain the two values are `0x1.b2706d2c3bd5fp-1` and `0x1.b2706d2c3bd60p-1`. Both pass the floating residual filter and the increment check. The real-root conclusion uses the interval argument.

Each run writes fresh records beneath its output directory. In `logs/path-L-N.json`, the fields `X`, `old`, `y`, `new` identify the incoming center, incoming radii, proposed endpoint and outgoing radii by digest. The local and exclusion fields describe different tests. `logs/anchored.json` indexes the three secant rounds from zero. `logs/absolute-barrier.json` holds the lower witness. Arrays under `data/` are little-endian binary64 in row-major order. The integrated Jacobian array has axes [site, offset, output, input, endpoint], with offsets −2 through 2 and lower bound first. The dense matrices have 704 rows and columns. Keep generated data and diagnostics outside the distributed source directory.

## Trust assumptions and scope

The proof requires the correct transcription of the Hamiltonian, valid initial, chart, residual, derivative and interval bounds, and correct execution. In particular use IEEE binary64 with nearest rounding, gradual underflow, working outward stepping and no unsafe reassociation, fast math or fused contraction. The runtime checks cover only part of these requirements. Different arithmetic or libraries can change a proposal or a digest. Investigate such changes before accepting a new record. The integer matrix replay alone cannot prove containment of the true integrated Jacobian. No end-to-end formal verification of this executable is claimed.

This replay covers only the five cases listed above. For the separate exclusion at 16,384 sites see [Theorem 6.12 through Corollary 6.14](../../four-exclusion.tex). Existence there requires the local enclosure hypothesis. The five-grid replay gives no conclusion about other grids, roots outside the budget, other gauges, the full three-dimensional problem or continuum limits. See the [terms at the pinned revision](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/TERMS.md) and the [software notice](LICENSE). The software license does not extend to the manuscript or experimental records.
