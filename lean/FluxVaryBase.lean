import BridgeBase
import GowdyDensityCalculus

/-! Pointwise derivatives along q' = q S q. Only positivity of the
base determinant is needed. The perturbing field is arbitrary. -/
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

open Gowdy Filter

variable {X W : V} {S : Mat}

theorem vary_q (X W : V) (i j : Axis) :
    HasDerivAt (fun r : ℝ => q (X+r • W) i j) (q W i j) 0 := by
  simp_rw [← affineQ_curve]
  exact (affineQ X W i j).tangent

private def altDet : (Axis → ℝ) [⋀^Axis]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Axis → ℝ) [⋀^Axis]→ₗ[ℝ] ℝ) with
    cont := continuous_id.matrix_det }

private theorem altDet_diff (A J : Mat) :
    altDet.toContinuousMultilinearMap.linearDeriv A (J * A) = J.trace * A.det := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i ((J*A) i)).det) = _
  have row (i : Axis) : (J*A) i = ∑ k, J i k • A k := by
    funext j
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp only [row,Matrix.det_updateRow_sum,smul_eq_mul,← Finset.sum_mul,Matrix.trace,
    Matrix.diag_apply]

theorem vary_vol (hd : 0 < (q X).det) (hq : q W = q X * S * q X) :
    HasDerivAt (fun r : ℝ => vol (X+r • W))
      (vol X / 2 * ∑ i, ∑ j, q X i j * S i j) 0 := by
  have H : HasDerivAt (fun r : ℝ => q (X+r • W)) (q W) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => vary_q X W i j
  have D := (altDet.hasFDerivAt (q X)).comp_hasDerivAt_of_eq 0 H (by simp)
  have E : (q X * S).trace = ∑ i, ∑ j, q X i j * S i j := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show q X j i = q X i j from congrArg (fun M => M i j) (q_symmetric X),mul_comm]
  have C := altDet_diff (q X) (q X * S)
  rw [← hq,E] at C
  have Hdet : HasDerivAt (fun r : ℝ => (q (X+r • W)).det)
      ((∑ i, ∑ j, q X i j * S i j) * (q X).det) 0 := D.congr_deriv C
  apply (Hdet.sqrt (by simpa using hd.ne')).congr_deriv
  simp only [zero_smul,add_zero]
  have hn : vol X ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have sq : vol X ^ 2 = (q X).det := Real.sq_sqrt hd.le
  change _ / (2 * vol X) = _
  rw [← sq]
  field_simp

theorem vary_inv (hd : 0 < (q X).det) (hq : q W = q X * S * q X) (i j : Axis) :
    HasDerivAt (fun r : ℝ => inv (X+r • W) i j) (-S i j) 0 := by
  let J := inverseVar X W hd
  let L : Mat := Matrix.of fun a b => (J a b).slope
  have C : Continuous (fun r : ℝ => (q (X+r • W)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    simp only [q,Matrix.of_apply]
    fun_prop
  have U : ∀ᶠ r : ℝ in 𝓝 0, (q (X+r • W)).det ≠ 0 :=
    (C.tendsto 0).eventually_ne (by simpa using hd.ne')
  have M : L * q X + (q X)⁻¹ * q W = 0 := by
    ext a b
    have A : HasDerivAt (fun r : ℝ => ∑ k, inv (X+r • W) a k * q (X+r • W) k b)
        (∑ k, ((J a k).slope * q (X+(0:ℝ) • W) k b +
          inv (X+(0:ℝ) • W) a k * q W k b)) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      exact (J a k).tangent.fun_mul (vary_q X W k b)
    have B : HasDerivAt (fun _ : ℝ => (1:Mat) a b) 0 0 := hasDerivAt_const _ _
    have E := A.unique (B.congr_of_eventuallyEq (by
      filter_upwards [U] with r hr
      exact congrFun (congrFun (Matrix.nonsing_inv_mul (q (X+r • W))
        (isUnit_iff_ne_zero.mpr hr)) a) b))
    simp only [zero_smul,add_zero,Finset.sum_add_distrib] at E
    exact E
  have I := isUnit_iff_ne_zero.mpr hd.ne'
  rw [hq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ I,Matrix.one_mul,
    ← Matrix.add_mul] at M
  have K := congrArg (fun Y : Mat => Y * (q X)⁻¹) M
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ I,Matrix.mul_one,Matrix.zero_mul] at K
  exact (J i j).tangent.congr_deriv (congrArg (fun Y : Mat => Y i j)
    (add_eq_zero_iff_eq_neg.mp K))

#print axioms vary_vol
#print axioms vary_inv
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
