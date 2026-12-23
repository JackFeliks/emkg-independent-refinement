# Root counts and branch selection for implicit midpoint steps in EMKG Hamiltonians

Jacek Feliks · Manuscript for mathematical review · 23 December 2026

Start with [EMKG.pdf](EMKG.pdf). The source is [EMKG.tex](EMKG.tex). Equation, theorem and table numbers below refer to that PDF. The supplement is organized by mathematical claim. See [reproduction instructions](REPRODUCE.md), [numerical evidence](NUMERICS.md) and [toolchains](TOOLCHAIN.md). The proofs of Sections 2–6 do not depend on the three-dimensional formalization.

See also the [claim map](CLAIMS.md), [verification record](VERIFICATION.md) and [changes from earlier work](CHANGELOG.md).

Short program paths in the paper start in `supplement/`. The root checker `verify_roots.py` is in [the diagonal directory](supplement/diagonal/verify_roots.py).

For a short example, turn to “What one row proves” in Section 6. The bound for one shift component lies twelve integer units below the limit. The [Lean program](supplement/rows/RowBridge.lean) checks that example and applies its row test to the full data. The [existence proof](supplement/rows/RowExistence.lean) uses two real bounds on the normalized map. The [instructions](supplement/rows/README.md) explain what remains to be verified about the interval calculation.

## What to check first

| Location | Question | Material to inspect |
| --- | --- | --- |
| Lemma 2.1 and Theorem 3.1 | Does elimination preserve every admissible matrix root and exclude the extraneous signs? | [Hamiltonian derivatives](supplement/diagonal/check_field.py), [substitutions](supplement/diagonal/check_reduction.py), [root isolation](supplement/diagonal/verify_roots.py), [results](supplement/diagonal/verified.txt) |
| Corollary 3.2 and Proposition 3.3 | Which branch starts at the input, and can vector variables restore acceptance? | Tables 1–3 and [additional derivatives](supplement/diagonal/check_extended.py). Corollary 7.3 compares the two increments. |
| Proposition 3.4 | Why does the cubic defect concern a moving initial state? | The last check in [check_reduction.py](supplement/diagonal/check_reduction.py) differentiates the diagonal Hamiltonian directly. |
| Corollary 3.5 | Does the constraint also fail at a fixed input? | [Exact series](supplement/diagonal/fixed.py) and [rational enclosures](supplement/diagonal/interval.py) distinguish the derivatives at fourth order and prove strict signs for 0 < k ≤ 1/100. |
| Theorem 3.6 | Can an unaccepted root with a nonzero link escape the count? | [Stress matrix and two weighted traces](all-roots.tex) and [subdivision](supplement/diagonal/links.py). All original-coordinate trigonometric vectors must be formed before a change of basis. |
| Proposition 4.1 | Does gauge symmetry give a nodal conserved quantity? | The canonical brackets of Section 4. The spatial acceptance rule in (4.5) uses a fixed coordinate system. |
| Proposition 5.1 and Corollary 6.2 | Exactly which hypotheses imply local existence and uniqueness? | [Calculation, assumptions and archived inputs](supplement/verified/README.md). Check the Hamiltonian transcription and interval operations before relying on the local conclusion. |
| Theorem 5.2, Table 4 and Result 6.3 | Can one meet the same radius cap after maximizing each coefficient separately? | [Rational optimization](supplement/radii/optimal.py), [results](supplement/radii/verified.txt), [pooling before rounding](supplement/radii/pooling.py) and [obstructions on finer grids](supplement/radii/barriers/check.py). |
| Theorem 6.4 and Corollary 6.5 | Is the full logarithmic norm small in the centered metric? | The explicit alternating direction, the tangent curve and the [box checks](supplement/verified/verify.py). The archived energy ratios concern a separate diagnostic. |
| Proposition 6.6 and Result 6.7 | Does restricting the endpoints to the zero Gauss level restore monotonicity? | [Box bounds, interior points and midpoint defect](supplement/radii/tangent.py). The two signs are proved in the text. |
| Proposition 6.8 and Corollary 6.9 | Can the chain rule replace a centered difference? | [Two witnesses](supplement/flux.py) and [all eight suprema and two exact half-sums](supplement/radii/flux.py) show why this substitution fails. |
| Proposition 6.10 | Can a norm common to two fixed states bound the logarithmic norm independently of mesh size? | [The invariant two-dimensional subspace](common.tex) gives a lower bound for each common inner product and a separate bound for every common norm. |
| Result 6.11 | How can a secant test exclude competitors even when the first two bounds exceed one? | The [finite-grid guide](supplement/finite/README.md) gives the separate offline replay for 29 steps through time 1/25. |
| Theorem 6.12 to Corollary 6.14 | How can the four steps at 16,384 sites exclude all accepted competitors? | [Reflection and elimination of the gravitational momenta](four-exclusion.tex) and [input bounds](supplement/radii/incoming.py). Existence is separate. |
| Proposition 7.2 and Theorem 7.4 | Where do the margin, the independent cutoffs and the translated error estimate enter? | [Analytic argument](sector3d.tex) and [Gauss correction](seed.tex). Theorem 7.4 states sufficient hypotheses. |
| Corollary 7.5 and Appendix A | What depends on the earlier regular path construction? | Unpack [EMKG-3D-Sources.zip](supplement/transfer/EMKG-3D-Sources.zip). Start with its README and Concordance.md. These locate the precise hypotheses, construction chart, step bound and uniqueness result. |

Corollary 7.6 applies the three-dimensional construction to the constant input of Section 2. At the first step, four homogeneous roots give a lower bound for the full count. Transported acceptance singles out one successor even when competitors may vary from site to site. This holds for independently sufficiently fine meshes at a fixed sufficiently short horizon. It supplies no explicit mesh cutoff.

The [independent elimination](supplement/elimination/README.md) retains a signed square root, computes a different resultant and uses Sturm sequences. The [Lean addenda](supplement/algebra/README.md) treat ordered isotropy, reconstruction, the two oscillators and secant exclusion under explicit hypotheses. They have their own execution instructions. The separate [clearance lemma](supplement/clearance/TransferClearance.lean) gives a positive buffer in the same chart as the regular run. Check it after rebuilding paper A. The original source distribution is separate.

## Run the checks

Use a fresh extraction. The script below checks identifiers and arithmetic, compares fresh output with the tables and audits the earlier transcript records. Use Python 3.12.16 with SymPy 1.14.0 installed in the interpreter or virtual environment. Isolated checks exclude the user site. The checks also need LZMA, a POSIX shell and standard Unix utilities including unzip and sha256sum. Other versions have not been checked here. Keep assertions enabled.

```sh
sh check.sh
```

The discriminant is computed twice, by interpolation and by direct symbolic calculation. The offline check recomputes the linear and total row sums from the archived integers and tests four deliberate corruptions. The separate scalar replay regenerates the floating-point rows and checks every upward rounding. The independent computation on the larger grids is limited to the supplied selected rows. The larger-grid data include the selected dyadic coefficients, weights and earlier comparisons, without full reconstructed grids.

For the slower scalar replay from the five stored centers at 16,384 sites, see the [reference platform and AArch64 discrepancy](NUMERICS.md). Use a little-endian x86-64 Linux system with a C++20 compiler named g++, OpenMP, gradual underflow and binary64 arithmetic. The replay starts from the archived centers. It rebuilds the preconditioners and interval rows and tests every stored ceiling.

```sh
OMP_NUM_THREADS=5 python3 -B supplement/verified/replay.py
```

The [replay record](supplement/verified/replay.log) contains four raw table digests. The replay depends on the floating-point environment and the implementation of the Hamiltonian. See the [numerical notes](supplement/verified/README.md) for the trust assumptions and the separate local energy diagnostic. Both MPFI and Jet were rebuilt and run on all eight inputs. These programs evaluate a local diagnostic. The full Jacobian and the actual centered difference require separate tests.

The proof source archive contains 1,242 earlier Lean modules, original license notices, dependency locks and two historical build records. A successful offline check validates the inventory and the recorded transcripts. The nested README explains how to rebuild with the pinned compiler and dependencies. See the [verification record](VERIFICATION.md) for the status of the fresh build. The gauge-invariant transfer, the finite computations and the root count are separate arguments in this paper.

## Build the paper

See Section 5 of the [reproduction guide](REPRODUCE.md). Its commands regenerate the equation plot and compile the manuscript in separate temporary directories. Leave the distributed files unchanged when comparing checksums.

## Interpretation and provenance

The complete root count holds for the fixed homogeneous input of Section 2. At 128 or more sites per direction it covers all thirty homogeneous variables for 0 < k ≤ 3/8. It does not count spatially varying roots. For the four steps at 16,384 sites, uniqueness applies inside a product of four boxes under the enclosure hypothesis. Control over each larger trial box for the same incoming enclosure extends uniqueness to the product of the trial boxes. The [comparison proof](four-exclusion.tex) excludes any other accepted successor for every input in the four incoming boxes. Together with local existence this gives uniqueness among all accepted four-step histories from each fixed input in the initial box. For the five grid and step counts of Result 6.11, interval bounds imply uniqueness among all accepted real histories through time 1/25 under the stated assumptions. A floating-point tolerance can admit two distinct proposals. None of these calculations determines the asymptotic cutoffs in the three-dimensional result.

The original software notice is preserved in [verified-original-license.txt](supplement/verified-original-license.txt). The [finite-grid code](supplement/finite/LICENSE) includes [selected earlier sources](supplement/finite/inputs/computational/LICENSE). The numerical notes identify the upstream data archives by digest. The three-dimensional distribution includes its own source attribution, licenses, and a concordance against the pinned revision cited in reference [3]. SHA256SUMS covers every distributed file except itself. The nested packages carry their own inventories.

### Fixed input and the Gauss level

Run the following from the paper directory with assertions enabled.
The first command needs SymPy. The two others use the standard library.

~~~sh
python3 -IB supplement/diagonal/fixed.py
python3 -IB supplement/diagonal/interval.py
python3 -IB supplement/radii/tangent.py
~~~

The first calculation distinguishes the projected density from the full
lapse derivative at fourth order. The second certifies the uniform range
of fixed-input steps by rational enclosures, including the upper bound
on the derivative of the midpoint map. The last checks the bounds on all nine boxes, interior points on the zero Gauss level in the five time slices and the departure of the four midpoint boxes from that level. The two signs of the
residual pairing follow in the paper. They give no root count on the grid.
