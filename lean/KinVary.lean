import KinVaryBase

/-! The full kinetic metric derivative in an arbitrary pointwise
direction q' = q S q. The momentum and the four gauge slots are free. -/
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

private theorem strain_trace (X : V) (S : Mat) :
    (∑ i, ∑ j, q X i j * S i j) = (q X * S).trace := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show q X j i = q X i j from congrArg (fun M => M i j) (q_symmetric X),mul_comm]

private theorem trace_rotate (Q S R : Mat) :
    (Q * S * R).trace = (R * Q * S).trace := by
  rw [Matrix.trace_mul_comm (Q*S),← Matrix.mul_assoc]

private theorem kin_algebra (Q P S : Mat) (v k : ℝ) (hv : v ≠ 0) :
    ((0 * v - k * (v / 2 * (Q * S).trace)) / v^2 *
       ((Q*P*(Q*P)).trace - (Q*P).trace^2 / 2) +
      k / v * ((Q*S*Q*P*(Q*P) + Q*P*(Q*S*Q*P)).trace -
        2 * (Q*P).trace * (Q*S*Q*P).trace / 2)) =
    (((-(k / v * ((Q*P*(Q*P)).trace - (Q*P).trace^2 / 2))/2) • Q + (k/v) •
      ((2 : ℝ) • (Q*P*Q*P*Q) - (Q*P).trace • (Q*P*Q))) * S).trace := by
  have E : (Q*S*Q*P).trace = (Q*P*Q*S).trace := by
    rw [Matrix.mul_assoc (Q*S),trace_rotate]
  have F : (Q*S*Q*P*(Q*P)).trace = (Q*P*Q*P*Q*S).trace := by
    rw [Matrix.mul_assoc (Q*S*Q),Matrix.mul_assoc (Q*S),trace_rotate]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  rw [Matrix.trace_mul_comm (Q*P) (Q*S*Q*P),F,E]
  field_simp
  ring

theorem kin_vary (κ : ℝ) (hf : RegularFields f) {z : SpaceTime} {W : SpaceTime → V} {S : Mat}
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) :
    HasDerivAt (fun r : ℝ => kinN κ (f.X z + r • W z) (f.P z)) ((kinCoef κ f z * S).trace) 0 := by
  have V := vary_vol (hf.det z) hq
  rw [strain_trace] at V
  have H : MatLine (fun r : ℝ => q (f.X z + r • W z)) (q (W z)) := vary_q _ _
  rw [hq] at H
  have M := H.mul_const (q (f.P z))
  have C := (M.mul M).trace.fun_sub ((M.trace.fun_mul M.trace).div_const 2)
  have hv : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have D := ((hasDerivAt_const (0:ℝ) κ).div V (by simpa using hv)).fun_mul C
  have J (X P : Physical.V) : kinN κ X P = κ / vol X *
      ((q X*q P*(q X*q P)).trace - (q X*q P).trace^2 / 2) := rfl
  simp only [J,pow_two]
  apply D.congr_deriv
  simp only [Pi.div_apply,zero_smul,add_zero,kinCoef,J,← sq (q (f.X z)*q (f.P z)).trace,← two_mul,
    mul_comm (q (f.X z)*S*q (f.X z)*q (f.P z)).trace (q (f.X z)*q (f.P z)).trace]
  convert kin_algebra (q (f.X z)) (q (f.P z)) S (vol (f.X z)) κ hv using 1
  ring

#print axioms kin_vary
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
