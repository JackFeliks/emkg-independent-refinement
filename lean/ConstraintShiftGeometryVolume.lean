import ConstraintBrackets
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Spatial volume derivative and the Christoffel contraction against
an arbitrary symmetric momentum. The inverse metric gives its trace. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private def detMap : (Axis → ℝ) [⋀^Axis]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Axis → ℝ) [⋀^Axis]→ₗ[ℝ] ℝ) with
    cont := continuous_id.matrix_det }

private theorem det_differential (A B : Mat) :
    detMap.toContinuousMultilinearMap.linearDeriv A (B * A) = B.trace * A.det := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i ((B*A) i)).det) = _
  have row (i : Axis) : (B*A) i = ∑ k, B i k • A k := by
    funext j
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp only [row,Matrix.det_updateRow_sum,smul_eq_mul,← Finset.sum_mul,Matrix.trace,
    Matrix.diag_apply]

theorem det_along {f : Fields} (hf : RegularFields f) (z : SpaceTime) (j : Axis) :
    HasDerivAt (fun r : ℝ => (q (f.X (z+r • direction j))).det)
      ((q (spatialD f.X z j) * (q (f.X z))⁻¹).trace * (q (f.X z)).det) 0 := by
  let A := q (f.X z)
  let U := q (spatialD f.X z j)
  have H : HasDerivAt (fun r : ℝ => q (f.X (z+r • direction j))) U 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro k
    have H := Gowdy.line_derivative hf.X z (direction j)
    exact ((EuclideanSpace.proj (index i k) : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 H).div_const _
  have D := (detMap.hasFDerivAt A).comp_hasDerivAt_of_eq 0 H (by simp [A])
  have m : (U * A⁻¹) * A = U := by
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hf.det z).ne'),
      Matrix.mul_one]
  have d := det_differential A (U * A⁻¹)
  rw [m] at d
  exact D.congr_deriv d

private theorem contract_lower (X : V) (Y : Axis → V) (hd : 0 < (q X).det)
    (i j k : Axis) :
    2 * (∑ b, q X k b * gamma X Y b i j) =
      q (Y i) j k + q (Y j) i k - q (Y k) i j := by
  let H := fun c => q (Y i) j c + q (Y j) i c - q (Y c) i j
  have K : 2 * (∑ b, q X k b * gamma X Y b i j) =
      ∑ b, ∑ c, q X k b * (q X)⁻¹ b c * H c := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [gamma,H,inv,mul_assoc,← Finset.mul_sum]
    ring
  rw [K,Finset.sum_comm]
  simp only [← Finset.sum_mul,← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd.ne')]
  simp [Matrix.one_apply,H]

theorem christoffel_contraction (X : V) (Y : Axis → V) (hd : 0 < (q X).det)
    (P : Mat) (hs : P.transpose=P) (j : Axis) :
    2 * (∑ i, ∑ b, gamma X Y b i j * (P * q X) i b) =
      ∑ i, ∑ k, P i k * q (Y j) i k := by
  have H (i : Axis) : 2 * (∑ b, gamma X Y b i j * (P * q X) i b) =
      ∑ k, P i k * (q (Y i) j k + q (Y j) i k - q (Y k) i j) := by
    simp only [Matrix.mul_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← contract_lower X Y hd i j k,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have C : (∑ i, ∑ k, P i k * q (Y i) j k) = ∑ i, ∑ k, P i k * q (Y k) i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have S : P k i = P i k := congrFun (congrFun hs i) k
    have Q : q (Y k) j i = q (Y k) i j := congrFun (congrFun (q_symmetric _) i) j
    rw [S,Q]
  rw [Finset.mul_sum]
  simp only [H,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,C]
  ring

theorem volume_connection {f : Fields} (hf : RegularFields f) (z : SpaceTime) (j : Axis) :
    spatialD (volume f) z j = volume f z * ∑ i, spatialLeviCivita f.X i i j z := by
  have D := (det_along hf z j).sqrt (by simpa using (hf.det z).ne')
  have H := (Gowdy.line_derivative (volume_smooth hf) z (direction j)).unique D
  have hi : ((q (f.X z))⁻¹).transpose = (q (f.X z))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]
  have G := christoffel_contraction (f.X z) (spatialD f.X z) (hf.det z) _ hi j
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hf.det z).ne')] at G
  simp [Matrix.one_apply] at G
  have T : (q (spatialD f.X z j) * (q (f.X z))⁻¹).trace =
      2 * ∑ i, spatialLeviCivita f.X i i j z := by
    simp only [spatialLeviCivita_eq_gamma _ hf.X,G]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show q (spatialD f.X z j) k i = q (spatialD f.X z j) i k from
      congrFun (congrFun (q_symmetric _) i) k]
  simp only [zero_smul,add_zero,T] at H
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have sq : volume f z ^ 2 = (q (f.X z)).det := Real.sq_sqrt (hf.det z).le
  rw [spatialD,H]
  change 2 * _ * (q (f.X z)).det / (2 * volume f z) = _
  rw [← sq]
  field_simp

#print axioms volume_connection
end EMKG.Full.Geometry.Charged.Jets.ADM
