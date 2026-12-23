# Changes in the 23 December 2026 preprint

This edition brings the homogeneous count, the spatial calculation and the three-dimensional selection argument into one manuscript. The [earlier joint distribution](https://github.com/JackFeliks/emkg-independent-refinement/tree/078e57e0570660c1ece26d6341f2818a2ad586cc) remains the reference for papers A and B. Its proof records, inconclusive trials and original definitions retain their original scope.

## Homogeneous steps

Paper B enclosed four diagonal roots at 1/100 and two at 3/8. It also reported the acceptance decisions along the continuous branch for two steps at L = 8192. The present paper excludes anisotropic solutions, counts all admissible roots in the zero-vector sector over an interval and proves a separate theorem about accepted roots in the larger homogeneous model. Any homogeneous root with nonzero links must have a nondiagonal midpoint metric with largest eigenvalue above h^(−4/3). Theorem 3.6 bounds the largest eigenvalue by 50 using the matrix momentum equation. Consequently the homogeneous count applies to all thirty variables for L ≥ 128 and 0 < k ≤ 3/8. The real-root checks now include a second elimination, the repeated factor of the discriminant and exact enclosures for both collisions.

The cubic defect for a moving family and the defect at the fixed isotropic input are distinct results. At the fixed input we give fourth-order coefficients for two lapse derivatives and a uniform small-step range for acceptance and the sign of the defect.

## Spatial steps

The paper separates the four local 16,384-site enclosures from the five smaller cases in which paper B could not exclude competitors. Uniform derivative bounds on the larger trial boxes extend the local uniqueness conclusion without a self-map on those larger boxes. A separate comparison after elimination of the gravitational momenta excludes a second accepted successor from any input in the four incoming boxes. This extends exclusion to the full budget at 16,384 sites. Existence still requires the interval enclosures. The Lean supplement checks the integer row predicate used by its executable and works out the tightest row of the first image bound. A further Lean proof uses the spare unit in the strict row sums to derive invertibility and existence under explicit bounds on the normalized map. A new secant calculation addresses those five cases under explicit interval assumptions. A numerical tolerance admits two distinct proposals on one of these steps. The [claim map](CLAIMS.md) locates the separate arguments.

The new checks quantify the loss from pooling site coefficients before rounding. They locate a tangent direction with large logarithmic norm, give both signs of the residual pairing on a Gauss level, and exhibit a separate obstruction for any norm shared by two equilibria. The diagnostic uses a collapsed local operator. Two explicit interval witnesses disprove a chain-rule substitution for the centered difference. A second calculation bounds the actual difference.

## Three-dimensional steps

Paper A treats the bare increment. The present paper compares two observed increments, proves a factor-two margin for transported selection and distinguishes a sufficient existence theorem from an application of the earlier construction. The appendix specifies the Hamiltonian and sign conventions. The proof uses the construction chart for both clearance and uniqueness. Applying the construction to the constant input gives a first step with at least four admissible roots but exactly one transported acceptance on sufficiently fine three-dimensional grids. At fixed k = 3/20 with at least 8192 sites per direction, translation invariance excludes a unique accepted endpoint. A direct argument with the unsquared equations gives the lower bound independently of root isolation. The appendix distinguishes symmetries of this update from invariance of the bare acceptance decision.

## Evidence

The [reproduction guide](REPRODUCE.md) separates offline checks, numerical executions and formal proofs. The original numerical documentation and historical source package remain unchanged. The additional Lean lemmas cover four algebraic arguments and the existence of a regular run with a uniform positive buffer in its construction chart. The [verification record](VERIFICATION.md) gives the checks and limitations for this edition.
