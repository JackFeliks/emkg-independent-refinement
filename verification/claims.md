# Claims and evidence

Jacek Feliks · 13 December 2026

Each link opens a declaration or an entire record. Section numbers refer to the
corresponding manuscript. The [index](claim-index.tsv) gives exact paths, line
numbers and file hashes. See [verification](README.md) for scope and checks.

[Paper A](#paper-a) · [Paper B](#paper-b)

## Paper A

| Location | Claim or check | Evidence |
|---|---|---|
| Table 1 | Continuum law and data | [`variational_iff L57`](../lean/VariationalLaw.lean#L57) · [`Constrained L38`](../lean/TorusData.lean#L38) · [`DataSmall L19`](../lean/DataSmall.lean#L19) · [`short_near L45`](../lean/DataSmall.lean#L45) |
| Table 1 | Local construction and recovery | [`physical_match L13`](../lean/PhysicalMatch.lean#L13) · [`Hyper.symmetrized L18`](../lean/HyperCauchy.lean#L18) · [`torus_cauchy L39`](../lean/TorusCauchyProof.lean#L39) · [`smooth_propagation L24`](../lean/WaveEndpoint.lean#L24) · [`reconstruct L43`](../lean/EinsteinFinish.lean#L43) · [`initial_constraints L42`](../lean/TorusData.lean#L42) · [`join_near L29`](../lean/JointCauchy.lean#L29) |
| Table 1 | Hamiltonian and observations | [`Full.H_eq L108`](../lean/Full.lean#L108) · [`Full.J L85`](../lean/Full.lean#L85) · [`observedRms L17`](../lean/Reconstruct.lean#L17) · [`Update L19`](../lean/Uncapped.lean#L19) · [`charge_update L29`](../lean/Existence.lean#L29) |
| Table 1 | Starts and initial edges | [`corrected_seed L26`](../lean/GravityData.lean#L26) · [`Corrected.edges L88`](../lean/RegSeed.lean#L88) · [`hessian_identity L31`](../lean/RegSeedHessian.lean#L31) · [`unit_initialization L26`](../lean/ChargedInitSpatial.lean#L26) · [`initialGrid_edges L112`](../lean/RegUnitEdge.lean#L112) |
| Table 1 | Positive energy and increments | [`coupled_equivalence L96`](../lean/Coercive.lean#L96) · [`stage_power L28`](../lean/StagePower.lean#L28) · [`split_chord L23`](../lean/FastChord.lean#L23) · [`hamiltonian_split L50`](../lean/HamiltonianSplit.lean#L50) · [`uncapped L57`](../lean/Uncapped.lean#L57) |
| Table 1 | Spatial comparison | [`NearFlat.solve L58`](../lean/NearFlatReference.lean#L58) · [`RegRefRate L17`](../lean/RegRefSpec.lean#L17) · [`cubic_test L26`](../lean/RegRefTest.lean#L26) · [`reg_ref_actual L24`](../lean/RegRefActual.lean#L24) · [`reg_ref_solution_rate L73`](../lean/RegRefRate.lean#L73) |
| Table 1 | Translated forcing and growth | [`gradient_rectangle L16`](../lean/RegGrad.lean#L16) · [`velocity_rectangle L15`](../lean/RegScatter.lean#L15) · [`partner_force L38`](../lean/RegForce.lean#L38) · [`partner_step L29`](../lean/RegStage.lean#L29) · [`triple_track L56`](../lean/RegSum.lean#L56) · [`cubic_evolution L33`](../lean/RegGain.lean#L33) |
| Table 1 | History and competitors | [`regular_run L41`](../lean/RegRun.lean#L41) · [`regular_path_full L34`](../lean/RegPath.lean#L34) · [`guard_steps L73`](../lean/ChooseGuard.lean#L73) · [`one_sided_unique L53`](../lean/ActualSmooth.lean#L53) · [`Determined.unique L81`](../lean/ActualSmooth.lean#L81) |
| Table 1 | Prefix quantifiers | [`RegularJoint.uniform L126`](../lean/RegJointBase.lean#L126) · [`RegularJoint.unique L140`](../lean/RegJointBase.lean#L140) · [`Independent L48`](../lean/RegEnd.lean#L48) · [`independent_exact L66`](../lean/RegEnd.lean#L66) · [`both_initializations L48`](../lean/RegUnit.lean#L48) |
| Table 1 | Cells and tests | [`Track L24`](../lean/GravityTrack.lean#L24) · [`PrimaryTrack L63`](../lean/PrimaryBlocks.lean#L63) · [`GravityTests L21`](../lean/GravityJoint.lean#L21) · [`Propagates L72`](../lean/GravityTrack.lean#L72) · [`measured_rate L40`](../lean/GravityRate.lean#L40) |
| Table 1 | Derivative targets | [`SlopeLimit L33`](../lean/RegAccepted.lean#L33) · [`centered_physical_slope L41`](../lean/RegSlopeRate.lean#L41) · [`continuumSlope_spatialD L57`](../lean/RegSlopeRate.lean#L57) · [`CenterLimit L23`](../lean/RegEnd.lean#L23) |
| Table 1 | Examples and limits | [`rotating_exact L26`](../lean/RegExample.lean#L26) · [`transverse_exact L51`](../lean/RegExample.lean#L51) · [`sharp_magnetic L23`](../lean/ScaleSharp.lean#L23) · [`PicardRate L58`](../lean/SpeedPicard.lean#L58) · [`CFLJoint L58`](../lean/SpeedLimit.lean#L58) |
| Table 1 | Reader checks | [`read_both L48`](../checks/Prefix.lean#L48) · [`square_grid L68`](../checks/Prefix.lean#L68) · [`large_ratio L86`](../checks/Prefix.lean#L86) · [`transverse_case L101`](../checks/Prefix.lean#L101) · [`magnetic_case L115`](../checks/Prefix.lean#L115) · [`gauss_on_cells L143`](../checks/Prefix.lean#L143) |
| §11.2 | At least four full-lattice exact updates | [`four_updates L48`](../computational/lean-additions/DiagMultiplicity.lean#L48) |
| §3 | Joined solution supplies spacetime | [`Joined.actual L23`](../lean/JointCauchy.lean#L23) |
| §3 | Spacetime extends development | [`Spacetime L19`](../lean/SpacetimeEndpoint.lean#L19) |
| §3 | Regularity and periodicity | [`Development L24`](../lean/SmoothSequence.lean#L24) |
| §4 | Canonical derivative equation | [`Canonical L103`](../lean/Relative.lean#L103) |
| §5 | Comparison region | [`Region L17`](../lean/StencilSource.lean#L17) |
| §5 | Joint rate | [`jointError L22`](../lean/GridLimit.lean#L22) |
| §12 | Reader hypotheses | [`PrefixCheck L22`](../checks/Prefix.lean#L22) · [`read_prefix L34`](../checks/Prefix.lean#L34) |
| §12 | Source build, dependencies and controls | [`VERIFICATION.md`](../VERIFICATION.md) · [`REPRODUCE.md`](../REPRODUCE.md) · [`modules.tsv`](../modules.tsv) · [`proof manifest`](proof-31ed91ce9078.sha256) |
| §12 | Active research hashes | [`ACTIVE_SOURCES.sha256`](A-records/ACTIVE_SOURCES.sha256) |
| §12 | Formal verification records, first build | [`build.txt`](A-records/first/build.txt) · [`controls.txt`](A-records/first/controls.txt) · [`checked.txt`](A-records/first/checked.txt) · [`regressions.txt`](A-records/first/regressions.txt) · [`objects.sha256`](A-records/first/objects.sha256) |
| §12 | Formal verification records, second build | [`build.txt`](A-records/second/build.txt) · [`controls.txt`](A-records/second/controls.txt) · [`checked.txt`](A-records/second/checked.txt) · [`regressions.txt`](A-records/second/regressions.txt) · [`objects.sha256`](A-records/second/objects.sha256) |

## Paper B

| Location | Claim or check | Evidence |
|---|---|---|
| Table 6 | Local enclosure and chain | [`enclosure L13`](../computational/lean-additions/Validation.lean#L13) · [`validated_step L48`](../computational/lean-additions/Validation.lean#L48) · [`chart_step L114`](../computational/lean-additions/Validation.lean#L114) · [`chain L70`](../computational/lean-additions/Validation.lean#L70) · [`accepted_chain L139`](../computational/lean-additions/Validation.lean#L139) |
| Table 6 | Competitors and accepted prefixes | [`narrow_unique L17`](../computational/lean-additions/Isolation.lean#L17) · [`prefix_unique L43`](../computational/lean-additions/Isolation.lean#L43) |
| Table 6 | Energy recurrence | [`propagate L165`](../computational/lean-additions/Validation.lean#L165) · [`variable_energy L189`](../computational/lean-additions/Validation.lean#L189) |
| Table 6 | Diagonal multiplicity | [`four_updates L48`](../computational/lean-additions/DiagMultiplicity.lean#L48) · [`two_updates L38`](../computational/lean-additions/DiagMultiplicity.lean#L38) |
| Table 6 | Reduced field, input and Newton proposal | [`lattice.hpp`](../computational/EMKG-independent-test/lattice.hpp) · [`experiment.py`](../computational/EMKG-independent-test/experiment.py) · [`solver.cpp`](../computational/EMKG-independent-test/solver.cpp) · [`bandsolve.hpp`](../computational/EMKG-independent-test/bandsolve.hpp) · [`jets.hpp`](../computational/EMKG-independent-test/jets.hpp) |
| Table 6 | Stored pair and seven slots | [`guard.py`](../computational/EMKG-branch/numerics/guard.py) · [`steps.csv`](../computational/EMKG-branch/numerics/steps.csv) |
| Table 6 | Projection, online checks and adverse tests | [`spatial.py`](../computational/solver/spatial.py) · [`online.py`](../computational/solver/online.py) · [`bridge.cpp`](../computational/solver/bridge.cpp) · [`test_online.py`](../computational/solver/test_online.py) · [`test_validation.py`](../computational/solver/test_validation.py) · [`test_product.py`](../computational/solver/test_product.py) |
| Table 6 | Local enclosure and competitor exclusion | [`isolate.cpp`](../computational/solver/isolate.cpp) · [`isolate.py`](../computational/solver/isolate.py) · [`interval.hpp`](../computational/solver/interval.hpp) · [`spatial.cpp`](../computational/solver/spatial.cpp) · [`component.py`](../computational/solver/component.py) · [`uniqueness.py`](../computational/solver/uniqueness.py) |
| Table 6 | Diagonal multiplicity and signs | [`cubic/solve.py`](../computational/EMKG-independent-test/cubic/solve.py) |
| Table 6 | Diagonal exclusions and continuation at nodes 20, 30 | [`branch_control.py`](../computational/solver/branch_control.py) · [`results/continuation.json`](../computational/solver/results/continuation.json) · [`results/homogeneous.json`](../computational/solver/results/homogeneous.json) · [`results/isolate.json`](../computational/solver/results/isolate.json) |
| Table 6 | Small cases including failed exclusions | [`uniqueness.json`](../computational/solver/results/uniqueness.json) · [`component.json`](../computational/solver/results/component.json) · [`spatial.json`](../computational/solver/results/spatial.json) · [`validated128.json`](../computational/solver/results/validated128.json) · [`validated128.npz`](../computational/solver/results/validated128.npz) |
| Table 6 | Window contractions and failures | [`windows.json`](../computational/solver/results/windows.json) · [`large.json`](../computational/solver/results/large.json) · [`large_retry.json`](../computational/solver/results/large_retry.json) · [`field_boxes.json`](../computational/solver/results/field_boxes.json) · [`tail7_8_21.json`](../computational/solver/results/tail7_8_21.json) |
| Table 6 | 8192 trajectory and radius propagation | [`verify_large.py`](../computational/solver/verify_large.py) · [`slot_bound.py`](../computational/solver/slot_bound.py) · [`certify.py`](../computational/solver/certify.py) · [`results/validated8192.json`](../computational/solver/results/validated8192.json) · [`results/validated8192.npz`](../computational/solver/results/validated8192.npz) · [`results/tail6_12_20.json`](../computational/solver/results/tail6_12_20.json) · [`results/tail6_12_20.npz`](../computational/solver/results/tail6_12_20.npz) |
| Table 6 | Numerical comparison and diagnostics | [`reference/run.py`](../computational/EMKG-independent-test/reference/run.py) · [`diagnostics/site.py`](../computational/EMKG-independent-test/diagnostics/site.py) |
| Table 6 | Baseline, policy, costs and matched attempts | [`benchmark.py`](../computational/solver/benchmark.py) · [`compare_work.py`](../computational/solver/compare_work.py) · [`results/steps.csv`](../computational/solver/results/steps.csv) · [`results/runs.csv`](../computational/solver/results/runs.csv) · [`results/attempts.csv`](../computational/solver/results/attempts.csv) · [`results/matched_steps.csv`](../computational/solver/results/matched_steps.csv) |
| Table 6 | Conditional Lean replay and controls | [`isolation-inputs.txt`](../computational/solver/evidence/isolation-inputs.txt) · [`isolation-joint.log`](../computational/solver/evidence/isolation-joint.log) · [`lean-controls.log`](../computational/solver/evidence/lean-controls.log) |
| Table 6 | Sensitivity and timing records | [`tests.log`](../computational/solver/evidence/tests.log) · [`matched.log`](../computational/solver/evidence/matched.log) · [`benchmark.log`](../computational/solver/evidence/benchmark.log) · [`uniqueness.log`](../computational/solver/evidence/uniqueness.log) · [`validated8192.log`](../computational/solver/evidence/validated8192.log) · [`verify_large.log`](../computational/solver/evidence/verify_large.log) |
