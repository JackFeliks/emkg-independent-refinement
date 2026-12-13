import KinVaryLegendre

/-! Exact cancellation of shift gradients under the Legendre map.
The two tensor slots and the density term are accounted for separately. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

namespace Motion
open Finset
variable {z : SpaceTime}

def principal (Q P K L : Mat) (a n : ℝ) : Mat :=
  (-(n * (K * Q⁻¹).trace)) • K +
  (2*n) • (a • (K*P*Q) + a • (Q*P*K)) + L -
  (n*(a*(K*P).trace) + (Q⁻¹*L).trace / 2) • Q - (n*(a*(Q*P).trace)) • K

private theorem mixed_rate (Q P K D B : Mat) (n : ℝ) :
    qRate Q K B n * P + Q * piRate P D B =
    (2*n) • (K*P) + B*(Q*P) - Q*P*B + B.trace • (Q*P) + Q*D := by
  simp only [qRate,piRate,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_assoc]
  abel

private theorem mixed_trace (Q P K D B : Mat) (n : ℝ) :
    (qRate Q K B n * P + Q * piRate P D B).trace =
    2*n * (K*P).trace + B.trace * (Q*P).trace + (Q*D).trace := by
  rw [mixed_rate]
  simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm B]
  ring

theorem shift_cancel (Q P K D B : Mat) (a n : ℝ) (hd : 0 < Q.det)
    (hk : K = legendre a Q P) :
    derivativeK Q P K D B a n - (B*K + K*B.transpose) =
      principal Q P K (a • (Q*D*Q)) a n := by
  have E : (Q⁻¹*(a • (Q*D*Q))).trace = a * (Q*D).trace := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd.ne'),Matrix.one_mul,
      Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm]
  simp only [derivativeK,principal,mixed_trace,E,growth]
  rw [mixed_rate,hk]
  simp only [legendre,qRate,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  module

theorem normal_principal (hf : RegularFields f) (A : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (i j : Axis) :
    normalK κ f i j z =
      principal (q (f.X z)) (q (f.P z)) (admK κ f z)
        ((κ/volume f z) • (q (f.X z) * piNormal f z * q (f.X z)))
        (κ/volume f z) (lapse f z) i j := by
  have E := (along f (admK_smooth κ hf i j) z).unique (k_line hf A P i j)
  rw [normal_entry,E]
  exact congrArg (fun M : Mat => M i j) (shift_cancel (q (f.X z)) (q (f.P z))
    (admK κ f z) (piNormal f z) (shiftGrad f z) (κ/volume f z) (lapse f z) (hf.det z) rfl)

#print axioms normal_principal
end Motion
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
