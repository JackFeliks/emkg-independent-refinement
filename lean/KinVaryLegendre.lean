import KinVaryMaterial

/-! Advective differentiation of the Legendre map. Both the volume
density and the trace correction are differentiated on the moving slice. -/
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

private def alt : (Axis → ℝ) [⋀^Axis]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Axis → ℝ) [⋀^Axis]→ₗ[ℝ] ℝ) with
    cont := continuous_id.matrix_det }

private theorem alt_diff (A J : Mat) :
    alt.toContinuousMultilinearMap.linearDeriv A (J * A) = J.trace * A.det := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i ((J*A) i)).det) = _
  have row (i : Axis) : (J*A) i = ∑ k, J i k • A k := by
    funext j
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp only [row,Matrix.det_updateRow_sum,smul_eq_mul,← Finset.sum_mul,Matrix.trace,
    Matrix.diag_apply]

def growth (Q K B : Mat) (n : ℝ) := n * (K * Q⁻¹).trace + B.trace

private theorem rate_trace (Q K B : Mat) (n : ℝ) (hd : 0 < Q.det) :
    (qRate Q K B n * Q⁻¹).trace = 2 * growth Q K B n := by
  have U := isUnit_iff_ne_zero.mpr hd.ne'
  have H : (Q * B.transpose * Q⁻¹).trace = B.trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ U,
      Matrix.one_mul,Matrix.trace_transpose]
  simp only [qRate,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,
    H,Matrix.mul_assoc B Q Q⁻¹,Matrix.mul_nonsing_inv _ U,Matrix.mul_one,growth,smul_eq_mul]
  ring

theorem volume_line (hf : RegularFields f) (A : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) :
    HasDerivAt (fun r : ℝ => volume f (path f z r))
      (volume f z * growth (q (f.X z)) (admK κ f z) (shiftGrad f z) (lapse f z)) 0 := by
  let Q := q (f.X z)
  let U := qRate Q (admK κ f z) (shiftGrad f z) (lapse f z)
  let g := growth Q (admK κ f z) (shiftGrad f z) (lapse f z)
  have H : HasDerivAt (fun r : ℝ => q (f.X (path f z r))) U 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => q_line hf A P i j
  have D := (alt.hasFDerivAt Q).comp_hasDerivAt_of_eq 0 H (by simp [Q])
  have Y := Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr (hf.det z).ne')
  have E : (U*Q⁻¹)*Q = U := by rw [Matrix.mul_assoc,Y,Matrix.mul_one]
  have C : (U*Q⁻¹).trace = 2*g := rate_trace _ _ _ _ (hf.det z)
  have d := alt_diff Q (U * Q⁻¹)
  rw [E,C] at d
  have Hdet : HasDerivAt (fun r : ℝ => (q (f.X (path f z r))).det)
      (2*g * Q.det) 0 := D.congr_deriv d
  apply (Hdet.sqrt (by simpa using (hf.det z).ne')).congr_deriv
  simp only [path_zero]
  have hn : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have sq : volume f z^2 = Q.det := Real.sq_sqrt (hf.det z).le
  change 2*g*Q.det / (2 * volume f z) = volume f z * g
  rw [← sq]
  field_simp

def legendre (a : ℝ) (Q P : Mat) := a • (Q*P*Q - ((Q*P).trace/2) • Q)

def derivativeK (Q P K D B : Mat) (a n : ℝ) : Mat :=
  let U := qRate Q K B n
  let L := U * P + Q * piRate P D B
  (-a * growth Q K B n) • (Q*P*Q - ((Q*P).trace/2) • Q) +
    a • (L * Q + Q*P*U - ((L.trace/2) • Q + ((Q*P).trace/2) • U))

theorem k_line (hf : RegularFields f) (A : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) :
    MatLine (fun r => admK κ f (path f z r))
      (derivativeK (q (f.X z)) (q (f.P z)) (admK κ f z) (piNormal f z) (shiftGrad f z)
        (κ/volume f z) (lapse f z)) := by
  have Q := q_line hf A P
  have D := pi_line hf z
  have M := Q.mul D
  have V := volume_line hf A P
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have a : HasDerivAt (fun r : ℝ => κ / volume f (path f z r))
      (-(κ/volume f z) * growth (q (f.X z)) (admK κ f z) (shiftGrad f z) (lapse f z)) 0 := by
    apply ((hasDerivAt_const (0:ℝ) κ).div V (by simpa using hv)).congr_deriv
    rw [path_zero]
    field_simp
    ring
  have R := ((M.mul Q).sub (Q.smul (M.trace.div_const 2))).smul a
  simp only [path_zero] at R
  exact R

#print axioms k_line
end Motion
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
