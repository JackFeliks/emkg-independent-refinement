import SpatialEulerLocal
import ScalarVary
import KinVary

/-! Express both terms of the local variation against a symmetric
contravariant matrix S, with covariant metric variation q S q. -/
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

variable {W : SpaceTime → V} {z : SpaceTime} {S : Mat}

theorem symmetric_pair (B : Mat) (hS : S.IsSymm) :
    (B*S).trace = ∑ i, ∑ j, B i j * S i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (B i j * ·) (congrArg (fun M => M i j) hS.eq)

theorem local_pair (κ e μ : ℝ) (hf : RegularFields f) (hS : S.IsSymm)
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) :
    localMetricSlope κ e μ f W z =
      ((kinCoef κ f z - (volume f z/2) • stress3 e μ f z) * S).trace := by
  have E := ((kin_vary κ hf hq).fun_add (matter_vary hf hq e μ)).deriv
  unfold localMetricSlope
  refine E.trans ?_
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.smul_mul,Matrix.trace_smul,
    symmetric_pair (stress3 e μ f z) hS]
  simp only [volume,stress3,Matrix.of_apply,smul_eq_mul,neg_div,neg_mul,sub_eq_add_neg]

private theorem upper_rate (hf : RegularFields f)
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) (i j : Axis) :
    upperSlope f.X W i j z =
      (volume f z / 2 * ∑ a, ∑ b, q (f.X z) a b * S a b) * inv (f.X z) i j -
        volume f z * S i j := by
  have D := ((vary_vol (hf.det z) hq).fun_mul (vary_inv (hf.det z) hq i j)).deriv
  unfold upperSlope
  exact D.trans (by simp [sub_eq_add_neg,volume])

theorem ric_pair (κ : ℝ) (hf : RegularFields f) (hS : S.IsSymm)
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) :
    ricPart κ f W z =
      (((volume f z / κ) • (ric3 f z - (spatialScalar f.X z / 2) • q (f.X z))) * S).trace := by
  let c := volume f z / 2 * (∑ a, ∑ b, q (f.X z) a b * S a b)
  have E : (∑ i, ∑ j, upperSlope f.X W i j z * spatialRicci (G f) i j z) =
      c * spatialScalar f.X z - volume f z * (ric3 f z * S).trace := by
    rw [symmetric_pair _ hS]
    simp only [c,upper_rate hf hq,sub_mul,sum_sub_distrib,mul_assoc,
      mul_comm (S _ _) (spatialRicci _ _ _ _),ric3,Matrix.of_apply,spatialScalar,G,← mul_sum]
  rw [ricPart,E,Matrix.smul_mul,Matrix.trace_smul,Matrix.sub_mul,Matrix.trace_sub,
    Matrix.smul_mul,Matrix.trace_smul,symmetric_pair (q (f.X z)) hS]
  unfold c
  simp only [smul_eq_mul]
  ring

theorem unit_matrix_pair (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (z : SpaceTime) (S : Mat) (hS : S.IsSymm) :
    ((q (f.X z) * q (metricEuler κ e μ f (fun _=>1) z) * q (f.X z)) * S).trace =
      ((kinCoef κ f z - (volume f z/2) • stress3 e μ f z +
        (volume f z/κ) • (ric3 f z - (spatialScalar f.X z / 2) • q (f.X z))) * S).trace := by
  let B := q (f.X z) * S * q (f.X z)
  have T : B.transpose = B := by
    simp only [B,Matrix.transpose_mul,hS.eq,q_symmetric,Matrix.mul_assoc]
  let W : SpaceTime → V := fun _ => packInitial (B,0,0)
  have D : ContDiff ℝ ∞ W := contDiff_const
  have P : FieldPeriodic W := fun _ _ _ _ => rfl
  have Q : q (W z) = q (f.X z) * S * q (f.X z) := q_packInitial B T 0 0
  have E := unit_pair hk e μ hf hp D P z
  rw [local_pair κ e μ hf hS Q,ric_pair κ hf hS Q,Q] at E
  rw [Matrix.add_mul,Matrix.trace_add,← E]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (q (f.X z))]
  simp only [Matrix.mul_assoc]

#print axioms unit_matrix_pair
end SpatialEL
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
