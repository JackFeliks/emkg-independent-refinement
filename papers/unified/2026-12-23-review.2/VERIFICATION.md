# Verification record

Jacek Feliks · Research preprint for external review · 23 December 2026

This record distinguishes reproducible calculations, additional checks made during preparation and deductions that require further assumptions. It records no human peer review. Use [the claim map](CLAIMS.md) for precise scope, [the numerical record](NUMERICS.md) for bounds and platform differences and [the reproduction guide](REPRODUCE.md) to repeat the checks. The [edition manifest](SHA256SUMS) gives the input digests.

## Exclusion on the four steps

At 16,384 sites, [Theorem 6.12](four-exclusion.tex) compares two putative accepted solutions. After elimination of the gravitational momenta the reflected estimate gives a coefficient of at least 0.14. The matter contribution costs at most 0.03. The proof uses both link orientations and both spatial differences. It has not been formalized in Lean.

The [integer calculation](supplement/radii/incoming.py) checks 65,536 site boxes. The maximum norms of the two scaled configuration differences are below 0.165969 and 0.000061 for D and Z, respectively. All four incoming boxes meet the hypotheses. Existence in Corollary 6.14 requires the additional enclosure premise of Corollary 6.2.

## The integer row test in Lean

The [executable](supplement/rows/RowBridge.lean) checked 1,441,792 rows. The first table has one row attaining the maximum total, at site 2589 and field 6. Its coefficient sum is 23,238 and its additive term is 42,286. The kernel checked the example, both strict implications for a passing row and boundary cases with no axiom dependencies. Evaluation on the four decoded tables is an executable test. No theorem identifies the decoder with the archive format or the C++ implementation with its Hamiltonian.

Under the two real bounds in Section 6, the [row theorem](supplement/rows/RowExistence.lean) derives bijectivity, existence in the unit ball and uniqueness throughout the specified set. The proof and both extremal examples used only propext, Classical.choice and Quot.sound. Lean rejected a change of the uniform image bound from 65535/65536 to 65534/65536. The arithmetic proof and this implication have separate hypotheses.

## Exact calculations

* Direct computation and interpolation gave the same discriminant. After removing the zero at the origin the degree is 144. Its repeated factor has degree 28 and occurs twice. The factor and the degree-88 quotient are square-free and relatively prime. The repeated factor has no root in the closed interval from 0 to 3/8.
* Each open interval below has one simple critical value. At the four sample steps in the root classification table, the signs of the discriminant in order of increasing step size are negative, negative, positive and negative. The first is a collision at negative z. Only the second changes the admissible count. The signed reconstruction, sample counts and 14 jump decisions agree with the separate elimination using Sturm sequences.
* At k = 1/10 and L = 8192, exact substitution in all 18 coordinates of the matrix problem gave zero residual. The jump multiplied by one million had integer part 267113. Reflecting the scalar momentum preserved all four jump components but failed two equations. A second test on noncommuting matrices detected all six off-diagonal normalization changes.
* The six-parameter exclusion in Theorem 3.6 closed 1,220,739 terminal boxes by integer arithmetic. An additional calculation during preparation eliminated the positive auxiliary variable P by a quadratic equation and closed 69,401 terminal boxes in five parameters. Only the six-parameter program is included and used in the proof. Both counts refer to subdomains.
* The moving-family residuals vanished symbolically. The fixed-input expansion and rational enclosure checks verified the two fourth-order coefficients and the four strict ratio bounds in Corollary 3.5.

| Left endpoint | Right endpoint | Effect on admissible count |
| ---: | ---: | --- |
| 0.108226855984818 | 0.108226855984819 | None |
| 0.344262082941731 | 0.344262082941732 | Four to three at the fold, then two |

## Spatial computations

The little-endian x86-64 reference replay regenerated all four raw tables at 16,384 sites. All 1,441,792 rows, 33,161,216 upward roundings and the recorded extrema matched. Native AArch64 Linux failed at step one. The order of automatic differentiation operations differed. A separate diagnostic with reordered operations matched at that step. This additional diagnostic is outside the distributed replay. This preserves the failure of the original AArch64 run.

Independent rational checks covered the supplied compressed inequalities, exact field radii, coefficient pooling and selected finer-grid obstructions. The nine boxes contain 147,456 site and box pairs. The constraints and interior-point checks needed for the tangent argument passed. These checks do not prove global exclusion at 16,384 sites.

Both local programs were compiled and run on eight inputs. The 16 outputs matched all 152 recorded fields. Exact arithmetic on the binary64 inputs verified all eight upper ratios below 100. Instrumentation verified all 176 column minima and 2,883,584 positive pivot intervals. The failure of the centered chain-rule bound on two midpoint boxes and the corrected local bounds are reported in Section 6. The eight ratios supply no energy estimate for the full lattice.

The five smaller-grid histories ran successfully from the included source subset. The configuration check accepted the identity example and rejected a hull with a negative lapse and one containing indefinite metrics. During preparation all 25 output files agreed byte for byte with the calculation before that explicit domain check was added. The distribution includes the version with the check. The earlier comparison requires the earlier program. All 29 steps, 17 previously available input and radius pairs, 15 displayed upper bounds, 1,486,848 secant-matrix entries and both ten-pass refinements were checked. The three dyadic row maxima were approximately 1.1310011370, 1.0538259795 and 0.1998680156. The distinct floating-point proposals passed the numerical tolerance test. The secant argument requires the exact real equation. Its application assumes that the computed intervals enclose their targets.

## Formal scope

The four files in [the algebra supplement](supplement/algebra/README.md) passed elaboration with the pinned compiler at trust level zero using precompiled external dependencies. All eight axiom reports used only the permitted standard axioms. All four deliberately altered statements failed with the original proof scripts. These proofs establish specific algebraic implications. The manuscript supplies the reductions, the interval hypotheses and the connection with the Hamiltonian.

The earlier [three-dimensional source selection](supplement/transfer/EMKG-3D-Sources.zip) has 1,242 research modules identical to the pinned distribution. Its two transcript audits passed. The statement about the absence of a fresh replay in the nested README describes that historical package at the time it was prepared. The current checks are recorded here. The earlier theorem uses the bare observation. The proof of transported selection is given in Section 7.

A fresh Lean 4.31.0 build of paper A compiled all 1,242 research modules from source, reusing zero research objects. It used the nine clean dependency checkouts in the lockfile and their available compiled libraries. Kernel replay checked 16,375 logical constants after excluding nine runtime declarations. There were 150 axiom reports for 100 names. All 154 repeated theorem entries had matching types. A supplementary check replayed all 154 displaced proof bodies under fresh names. Six baselines passed and all six proof mutations were rejected. The six reader checks passed. The audit rejected 29 altered build transcripts and 12 altered control transcripts.

The [new clearance proof](supplement/clearance/TransferClearance.lean) used this build. Its single axiom report contained only propext, Classical.choice and Quot.sound. Reversing the radius inequality caused the unchanged proof to fail where it used strict positivity. This check covers the same-chart buffer under the premises of the earlier regular path theorem. It does not formalize the gauge comparison or the two-stage correction.

Paper B compiled 23 additional modules. The joint replay added Validation and Isolation to the earlier 1,242 modules. It checked 16,396 logical constants after ten runtime exclusions. The other 21 modules compiled separately. The budget, input and energy mutations failed in the intended proofs. The full historical numerical regression suite produced 21 matches, including the five previously undecided exclusions in their original form.

## Figure and limits

Regeneration from the reduced equations reproduced [the vector figure](branches.pdf) byte for byte. It illustrates the branches. Exact sign tests establish the counts. No uniform mesh threshold for the spatial experiment, global theory of arbitrary homogeneous roots with nonzero vectors, or convergence result for arbitrary gauge classes is asserted.
