import CurvedJoint

/-! A second development keeps the curvature and joint estimates even
when no static gauge gives an analytic representative. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}

open Subsidiary Repair.Midpoint.Gauge

theorem smooth_electric_joint :
    ∃ (T : ℝ) (f : Fields), 0 < T ∧ ¬ AnalyticRepresentative 2 f ∧
      (¬ AnalyticAt ℝ (f.E 0) (0,0)) ∧
      (∀ u ∈ Icc 0 T, ∀ x : Spatial,
        1/2 < normalMatterEnergy 2 1 f (u,x) ∧
        einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (u,x) < -1/4) ∧
      ∀ t ∈ Ioc 0 T, Joined 1 2 1 t electricData f ∧
        ConstraintsOn 1 2 1 t f ∧ CellJoint 1 2 1 t electricData f := by
  obtain ⟨R,f,E⟩ := nonanalytic_electric
  obtain ⟨r,hr,_,W⟩ := curved_window_all E.actual E.energy E.curvature
  obtain ⟨s,hs,_,A⟩ := flat_joined one_ne_zero (show (2:ℝ) ≠ 0 by norm_num)
    (gluedData.regular 1 2 1) (gluedData.periodic 1 2 1) E.actual (fun _ => config_flat)
  refine ⟨min r s,f,lt_min hr hs,E.physical,E.singular,fun u hu =>
    W u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩,fun t ht => ?_⟩
  have H := A t ⟨ht.1,ht.2.trans (min_le_right _ _)⟩
  exact ⟨H,H.actual.constraints,projected_cells ht.1 H.actual.regular H.actual.periodic
    (H.projected (fun _ _ => by simp [SpatialData.fields,dot]))⟩

#print axioms smooth_electric_joint
end EMKG.Full.Geometry.Charged.Jets.Cauchy
