import SpatialEulerRegular

/-! Localize the full metric variation at unit lapse. The linearized
spatial connection enters only through an exact periodic divergence. -/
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

theorem curv_integral (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (S : Test s) (t : ℝ) :
    spatialIntegral (curvatureSlope κ f.X (s • W)) t =
      spatialIntegral (fun z => s z * ricPart κ f W z) t := by
  let J (i : Axis) (z : SpaceTime) := (-1/κ) * ricciCurrent f W s i z
  have C (i) := ricciCurrent_test hf hp hW pW S i
  have K (i) : Test (J i) := (Linked.const (-1/κ)).mul (C i)
  have D (z : SpaceTime) : (∑ i, spatialD (J i) z i) =
      (-1/κ) * ∑ i, ∑ j, unitWeight f i j z * ricciSlope f.X (s • W) i j z := by
    rw [ricciCurrent_div hf hp hW pW S z,mul_sum]
    exact sum_congr rfl fun i _ =>
      RicciCalc.derivative_scale (C i).left (-1/κ) i z
  have E : curvatureSlope κ f.X (s • W) =
      fun z => s z * ricPart κ f W z + ∑ i, spatialD (J i) z i := by
    funext z
    rw [D]
    simp only [curvatureSlope,ricPart,upperSlope_smul hf.X hW s z (hf.det z),
      unitWeight,G,sum_add_distrib,mul_assoc,← mul_sum]
    ring
  rw [E]
  exact spatialIntegral_add_divergence (S.mul (ricPart_test κ hf hp hW pW)).left.continuous J
    (fun i => (K i).left) (fun i => (K i).periodic trivial) t

theorem unit_pair (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (z : SpaceTime) :
    (q (metricEuler κ e μ f (fun _ => 1) z) * q (W z)).trace =
      localMetricSlope κ e μ f W z + ricPart κ f W z := by
  have L := local_test κ e μ hf hp hW pW
  have R := ricPart_test κ hf hp hW pW
  apply localize (contraction_test κ e μ hf hp hW pW) (L.add R) z.1 _ z.2
  intro s S
  have U : Test (fun _ => 1) := Linked.const 1
  have H := (weighted_metric_curv_rate hk e μ hf hp U S hW pW z.1).unique
    (curvatureSlope_integral κ hf.X hW hf.det U S z.1)
  have B (p : SpaceTime) : q (s p • W p) = s p • q (W p) := by
    ext i j
    simp [q,mul_div_assoc]
  simp only [one_mul,B,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at H
  rw [curv_integral κ hf hp hW pW S] at H
  simp only [mul_add]
  rw [spatialIntegral_add (S.mul L).left.continuous (S.mul R).left.continuous]
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

#print axioms unit_pair
end SpatialEL
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
