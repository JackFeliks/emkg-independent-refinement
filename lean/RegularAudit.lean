import BoundsAudit
import RegEnd
import RegExample
import RegUnit

/-! Replay the full predecessor and inspect the new proof chain in a
single environment. The first aggregate import is for the audit only. -/
#print axioms Repair.PoissonBound.hessian_identity
#print axioms Repair.PoissonBound.correction_edge_mass
#print axioms EMKG.Full.Length.UC.quotient
#print axioms EMKG.Full.Length.uc_residual_config
#print axioms EMKG.Full.Length.stage_edge_length
#print axioms EMKG.Full.PositiveStep.split_edge_residual
#print axioms EMKG.Full.PositiveStep.reg_ref_actual
#print axioms EMKG.Full.PositiveStep.reg_ref_solution_rate
#print axioms EMKG.Full.Selector.cap_compact
#print axioms EMKG.Full.Selector.cap_convex
#print axioms EMKG.Full.Selector.cap_interior
#print axioms EMKG.Full.Selector.regular_run
#print axioms EMKG.Full.Selector.mixed_band_edges
#print axioms EMKG.Full.Selector.companion
#print axioms EMKG.Full.Selector.Rect.moving
#print axioms EMKG.Full.Selector.gradient_rectangle
#print axioms EMKG.Full.Selector.velocity_rectangle
#print axioms EMKG.Full.Selector.partner_force
#print axioms EMKG.Full.Selector.partner_step
#print axioms EMKG.Full.Selector.triple_track
#print axioms EMKG.Full.Selector.cubic_evolution
#print axioms EMKG.Full.Selector.slope_control
#print axioms EMKG.Full.Selector.sample_slope
#print axioms EMKG.Full.Selector.physical_slope
#print axioms EMKG.Full.Selector.continuumSlope_spatialD
#print axioms EMKG.Full.Selector.centered_physical_slope
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.edges
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.seed_transfer
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.edges_of_cubic
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_path_full
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_path
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularRun.prefix
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularRun.transfer
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularJoint.uniform
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularJoint.unique
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_limit
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.regular
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.general_regular_all
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.general_regular
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.slopes
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.SlopeLimit.centered
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.independent
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.independent_exact
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.electric_extrema
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.rotating_exact
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.transverse_exact
#print axioms EMKG.Full.Geometry.Charged.initialGrid_edges
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.seed_slopes
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.projected_independent
#print axioms EMKG.Full.Geometry.Charged.Jets.Cauchy.both_initializations
