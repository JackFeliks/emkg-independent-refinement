import GaugeCovScalar
import GaugeLieCanonical

/-! The volume density has Lie weight one. Its material derivative follows
from the actual determinant and the metric part of the momentum generator. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

def matrixD (m : Axis) (s : Scalar) (A : SpaceTime → Mat) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => md m s (fun w => A w i j) z

def B (m : Axis) (s : Scalar) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => dx s i z * δ j m

theorem trace_B (m : Axis) (s : Scalar) (z : SpaceTime) :
    (B m s z).trace = dx s m z := by
  simp [B,Matrix.trace,δ]

theorem metric_from_lie (e : ℝ) (hf : RegularFields f)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) : vel f m s t := by
  intro x i j
  have E : dt f.X (t,x) = packInitial (lieQMatrix f m s (t,x),0,0) :=
    congrArg (fun u : CanonicalPoint => u.1.1) (h x)
  unfold g
  rw [Planar.metric_dt hf.X,E,q_packInitial _ (lieQ_symmetric _ _ _ _)]
  rfl

theorem metric_matrix (hf : RegularFields f) (h : vel f m s t) (x : Spatial) :
    let z := (t,x)
    matrixD m s (fun p => q (f.X p)) z =
      B m s z * q (f.X z) + q (f.X z) * (B m s z).transpose := by
  intro z
  ext i j
  change md m s (g f i j) (t,x) = _
  rw [metric hf h]
  simp [B,δ,Matrix.mul_apply,g,z,mul_comm]

private def detMap : (Axis → ℝ) [⋀^Axis]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Axis → ℝ) [⋀^Axis]→ₗ[ℝ] ℝ) with
    cont := continuous_id.matrix_det }

private theorem det_differential (A J : Mat) :
    detMap.toContinuousMultilinearMap.linearDeriv A (J * A) = J.trace * A.det := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i ((J*A) i)).det) = _
  have row (i : Axis) : (J*A) i = ∑ k, J i k • A k := by
    funext j
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp only [row,Matrix.det_updateRow_sum,smul_eq_mul,← Finset.sum_mul,Matrix.trace,
    Matrix.diag_apply]

theorem along_md {u : Scalar} (hu : ContDiff ℝ ∞ u) (m : Axis) (s : Scalar)
    (z : SpaceTime) :
    HasDerivAt (fun r : ℝ => u (z + r • (timeAxis - s z • direction m))) (md m s u z) 0 := by
  apply (Gowdy.line_derivative hu z (timeAxis - s z • direction m)).congr_deriv
  simp [md,dt,dx,spatialD]

theorem volume_rate (hf : RegularFields f) (h : vel f m s t) (x : Spatial) :
    md m s (volume f) (t,x) = dx s m (t,x) * volume f (t,x) := by
  let z := (t,x)
  let A := q (f.X z)
  let J := B m s z
  let U := matrixD m s (fun p => q (f.X p)) z
  have H : HasDerivAt (fun r : ℝ => q (f.X (z + r • (timeAxis - s z • direction m)))) U 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => along_md (gs hf i j) m s z
  have D := (detMap.hasFDerivAt A).comp_hasDerivAt_of_eq 0 H (by simp [A])
  have Y := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (hf.det z).ne')
  have E : (U*A⁻¹)*A = U := by rw [Matrix.mul_assoc,Y,Matrix.mul_one]
  have C : (U*A⁻¹).trace = 2*dx s m z := by
    have X : U = J*A + A*J.transpose := metric_matrix hf h x
    have R : (J*A*A⁻¹).trace = J.trace := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (hf.det z).ne'),Matrix.mul_one]
    rw [X,Matrix.add_mul,Matrix.trace_add,R,Matrix.trace_mul_comm (A*J.transpose),
      ← Matrix.mul_assoc,Y,Matrix.one_mul,Matrix.trace_transpose,← two_mul,trace_B]
  have d := det_differential A (U * A⁻¹)
  rw [E,C] at d
  have Hdet : HasDerivAt
      (fun r : ℝ => (q (f.X (z + r • (timeAxis - s z • direction m)))).det)
      (2*dx s m z * A.det) 0 := D.congr_deriv d
  have R := (along_md (volume_smooth hf) m s z).unique
    (Hdet.sqrt (by simpa using (hf.det z).ne'))
  simp only [zero_smul,add_zero] at R
  change md m s (volume f) z = 2*dx s m z*A.det / (2*volume f z) at R
  have hn : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  have sq : volume f z^2 = A.det := Real.sq_sqrt (hf.det z).le
  rw [R,← sq]
  change 2*dx s m z*volume f z^2 / (2*volume f z) = dx s m z * volume f z
  field_simp
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov

namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact

theorem volume_lie (e : ℝ) {f : Fields} (hf : RegularFields f) {i : Axis} {s : Scalar}
    (S : Test s) {t : ℝ} (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f i s (t,x))
    (x : Spatial) :
    dt (volume f) (t,x) = dx (fun z => s z * volume f z) i (t,x) := by
  rw [product_dx S.left (volume_smooth hf)]
  exact sub_eq_iff_eq_add.mp (Cov.volume_rate hf (Cov.metric_from_lie e hf h) x)

#print axioms volume_lie
end EMKG.Full.Geometry.Charged.Jets.ADM
