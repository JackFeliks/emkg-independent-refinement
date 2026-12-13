import SpatialEulerRicci
import GaugeCovResponseBase
import GaugeMetricHessian

/-! Regularity for localization of the unit-lapse metric variation.
Pointwise differentiation is enough for the periodicity of the slopes. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}


namespace SpatialEL
variable {W : SpaceTime → V} {s : Scalar}

def ricPart (κ : ℝ) (f : Fields) (W : SpaceTime → V) : Scalar := fun z =>
  -(∑ i, ∑ j, upperSlope f.X W i j z * spatialRicci (G f) i j z) / κ

def contraction (κ e μ : ℝ) (f : Fields) (W : SpaceTime → V) : Scalar := fun z =>
  (q (metricEuler κ e μ f (fun _ => 1) z) * q (W z)).trace

private theorem slope_test (F : ℝ → Scalar)
    (h : ∀ z, ContDiffAt ℝ ∞ (fun w : ℝ × SpaceTime => F w.1 w.2) (0,z))
    (p : ∀ r, FieldPeriodic (F r)) : Test (fun z => deriv (fun r => F r z) 0) := by
  let L (w : ℝ × SpaceTime) := F w.1 w.2
  have E : (fun z => deriv (fun r => F r z) 0) =
      fun z => fderiv ℝ L (0,z) (1,0) := by
    funext z
    have H := homogeneous_line_change L (0,z) (1,0) ((h z).differentiableAt (by simp))
    have R (r : ℝ) : L ((0,z)+r • ((1,0) : ℝ × SpaceTime)) = F r z := by simp [L]
    simp only [R] at H
    exact H.deriv
  apply test
  · rw [E]
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact (((h z).fderiv_right (m:=∞) (by simp)).comp z
      (f:=fun a : SpaceTime => ((0:ℝ),a)) (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
      contDiffAt_const
  intro t x y hxy
  simp only [fun r => p r t x y hxy]

theorem local_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) :
    Test (localMetricSlope κ e μ f W) := by
  apply slope_test (localMetricEnergy κ e μ f W) (localMetric_smooth κ e μ hf hW)
  intro r t x y h
  have P := metricVariation_periodic hp pW r
  have D (i j) : spatialD (f.A j) (t,x) i = spatialD (f.A j) (t,y) i :=
    field_derivative_periodic (hf.A j) (hp.A j) (direction i) t x y h
  have F (i) : spatialD f.φ (t,x) i = spatialD f.φ (t,y) i :=
    field_derivative_periodic hf.φ hp.φ (direction i) t x y h
  simp only [localMetricEnergy,normalMatterEnergy,volume,P.X t x y h,P.P t x y h,
    P.φ t x y h,P.p t x y h,fun i => P.A i t x y h,fun i => P.E i t x y h]
  simp only [metricVariation,D,F]

theorem ricPart_test (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) :
    Test (ricPart κ f W) := by
  have K (i j : Axis) : Test (upperSlope f.X W i j) := by
    apply slope_test (fun r z => vol (f.X z + r • W z) * inv (f.X z + r • W z) i j)
      (fun z => metric_line_upper_smooth hf.X hW z (hf.det z) i j)
    intro r t x y h
    simp only [hp.X t x y h,pW t x y h]
  have H := Linked.sum fun i => Linked.sum fun j => (K i j).mul (ric_test hf hp i j)
  unfold ricPart
  simpa only [zero_sub] using ((Linked.const 0).sub H).div_const κ

theorem metricEuler_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) : FieldPeriodic (metricEuler κ e μ f s) := by
  have H {v : Scalar} (hv : Test v) (p : ∀ z, 0 < v z) :
      FieldPeriodic (normalMetricEL κ e μ f v) := by
    intro t x y h
    exact congrArg (fun c : CanonicalPoint => -c.1.2)
      (pure_flow_periodic κ e μ hf hp hv p t x y h)
  intro t x y h
  exact congrArg₂ (· - ·) (H (plusLapse_test S) (plusLapse_pos s) t x y h)
    (H (minusLapse_test S) (minusLapse_pos s) t x y h)

theorem contraction_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) :
    Test (contraction κ e μ f W) := by
  have S : Test (fun _ => 1) := Linked.const 1
  have Q := metric_entry_test (metricEuler_smooth κ e μ hf S) (metricEuler_periodic κ e μ hf hp S)
  unfold contraction
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Linked.sum fun i => Linked.sum fun j => (Q i j).mul (metric_entry_test hW pW j i)

#print axioms contraction_test
#print axioms local_test
end SpatialEL
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
