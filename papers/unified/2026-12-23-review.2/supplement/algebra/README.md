# Algebraic steps in the root count, metric bound and exclusion test

These Lean files concern real equations and inequalities in finite dimensions. They do not use the three-dimensional research modules. They use the same Lean and Mathlib pins as the earlier three-dimensional distribution.

## What is checked

Here (S) and (Q) denote the equations with labels `eq:diag-S` and `eq:diag-Q` in [the reduction](../../roots.tex). In the notation of the diagonal momentum equations, sort the entries as a ≥ b ≥ c. Set S = a+b+c, P = 2z/v and t = 1+z²/4. The P in this file is a positive scalar, distinct from the manuscript's eliminant P(k,z). The reconstruction of q gives P² = 4z²(1−a)(1−b)(1−c). The three left sides of equation (Q) share one right side.

* In [Isotropy.lean](Isotropy.lean), Midpoint.ordered_isotropy uses precisely this volume relation, equation (S), equality of the three left sides, the last (Q) equation, the ordering and the strict domain bounds to prove a = b = c. In particular there is no upper step-size restriction here. Sorting is justified by permutation symmetry of the three equations. Recovery of the equal momentum entries is immediate from the paper's reconstruction formula.
* In [Reconstruction.lean](Reconstruction.lean), specialize T = z²/t and U = d²/2 + 2d/3 + z²(z²/4−1/2)/t². Midpoint.remainder proves the polynomial identity after subtracting (9d²/4)A from the squared equation. Midpoint.reconstruction proves the equivalence with the unsquared equation when z > 0, b < 1 and H and I have no common zero. The statement includes the strict sign V > 0. The domain tests z > k/4 and b > −1 still apply separately.

* [CommonMetric.lean](CommonMetric.lean) checks both signed tests for a real positive definite form with an arbitrary cross term, then the lower bound for two oscillator matrices with the same frequency. Reduction of the lattice to the plane, sharpness and the separate argument for general norms are in the paper.
* [Secant.lean](Secant.lean) proves the obstruction for diagonal weights, exclusion from a strict weighted bound, and the same conclusion for a preconditioned secant matrix. The identity for the secant, interval coverage and numerical inequalities are hypotheses. No executable interval calculation is verified by Lean.

The Hamiltonian gradients, simultaneous diagonalization, elimination of the original momenta, specializations, absence of common zeros, root counts, fold and increment tests use the paper's proofs and the separate finite calculations. This supplement does not assert a formal verification of those steps.

## Run

Use the dependency setup from [the pinned reproduction instructions](https://github.com/JackFeliks/emkg-independent-refinement/blob/078e57e0570660c1ece26d6341f2818a2ad586cc/REPRODUCE.md). Select Lean 4.31.0 at commit 68218e876d2a38b1985b8590fff244a83c321783, Python 3.10 or later and Git. Set EMKG_LAKE_PACKAGES to the absolute path of the populated .lake/packages directory. Use nine clean checkouts and their compiled library artifacts. The included lockfile is copied verbatim from that commit. Keep EMKG_LEAN set to the absolute path of the pinned compiler selected in the earlier checkout. Run the following in this directory.

```sh
test -x "$EMKG_LEAN"
test -d "$EMKG_LAKE_PACKAGES"
"$EMKG_LEAN" --version
python3 -IB check_addenda.py
```

The check uses fresh temporary directories for the four files, Lean's zero trust level, warnings as errors and explicit axiom reports. It requires successful elaboration and only allows propext, Classical.choice and Quot.sound. It then changes equality b = c to b < c in the isotropy conclusion and reverses the strict sign in the reconstructed equation in separate disposable copies. Two more mutations remove the negative sign in the second plane test and allow equality in the final weighted exclusion test. All four changed proofs must be rejected. A rejected mutation detects sensitivity of the proof to that change. It does not by itself prove a proposition false.

The expected final line is `PASS 8 axiom reports, 4 original files, 4 rejected changes`. The external compiled libraries, toolchain and environment remain dependencies of this test.
