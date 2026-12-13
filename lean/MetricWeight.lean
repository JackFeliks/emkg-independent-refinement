import ContinuumDensity
import PhysicalRegular

/-! Spatial derivative of the contravariant metric density in the Hamiltonian. -/
noncomputable section

namespace EMKG.Full.Geometry
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff

/-- Componentwise derivative of a matrix-valued real curve at zero. -/
private def MatrixTangent (M : ℝ → Mat) (U : Mat) : Prop :=
  ∀ i j, HasDerivAt (fun r => M r i j) (U i j) 0

private theorem tangent_const (C : Mat) : MatrixTangent (fun _ => C) 0 := by
  intro i j
  exact hasDerivAt_const _ _

private theorem tangent_mul {M B : ℝ → Mat} {U T : Mat}
    (hM : MatrixTangent M U) (hB : MatrixTangent B T) :
    MatrixTangent (fun r => M r * B r) (U * B 0 + M 0 * T) := by
  intro i j
  simpa only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun a _ => (hM i a).fun_mul (hB a j)))

private theorem tangent_det_one {M : ℝ → Mat} {U : Mat}
    (hM : MatrixTangent M U) (h0 : M 0 = 1) :
    HasDerivAt (fun r => (M r).det) U.trace 0 := by
  have t (i j k l m n : I) := ((hM i j).fun_mul (hM k l)).fun_mul (hM m n)
  have h := (((((t 0 0 1 1 2 2).sub (t 0 0 1 2 2 1)).sub (t 0 1 1 0 2 2)).add
    (t 0 1 1 2 2 0)).add (t 0 2 1 0 2 1)).sub (t 0 2 1 1 2 0)
  simp only [Matrix.det_fin_three]
  apply h.congr_deriv
  simp [h0, Matrix.trace, Fin.sum_univ_succ]
  ring

/-- Jacobi's determinant formula obtained by translating the base matrix to the identity. -/
private theorem tangent_det {M : ℝ → Mat} {U : Mat} (hM : MatrixTangent M U)
    (hu : IsUnit (M 0).det) :
    HasDerivAt (fun r => (M r).det) ((M 0).det * ((M 0)⁻¹ * U).trace) 0 := by
  have hR : MatrixTangent (fun r => (M 0)⁻¹ * M r) ((M 0)⁻¹ * U) := by
    simpa using tangent_mul (tangent_const (M 0)⁻¹) hM
  have h := (tangent_det_one hR (Matrix.nonsing_inv_mul _ hu)).const_mul (M 0).det
  simpa only [← Matrix.det_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mul] using h

/-- Differentiate the product with the inverse and solve for its tangent. -/
private theorem tangent_inv {M : ℝ → Mat} {U : Mat} (hM : MatrixTangent M U)
    (hu : ∀ r, IsUnit (M r).det)
    (hI : ∀ i j, DifferentiableAt ℝ (fun r => (M r)⁻¹ i j) 0) :
    MatrixTangent (fun r => (M r)⁻¹) (-((M 0)⁻¹ * (U * (M 0)⁻¹))) := by
  let T : Mat := Matrix.of fun i j => deriv (fun r => (M r)⁻¹ i j) 0
  have hT : MatrixTangent (fun r => (M r)⁻¹) T := fun i j => (hI i j).hasDerivAt
  have h := tangent_mul hM hT
  have heq : U * (M 0)⁻¹ + M 0 * T = 0 := by
    ext i j
    have H := h i j
    simp only [Matrix.mul_nonsing_inv _ (hu _)] at H
    exact H.unique (hasDerivAt_const _ _)
  have hleft := congrArg (fun A : Mat => (M 0)⁻¹ * A) heq
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (hu 0), Matrix.one_mul] at hleft
  have hT' : T = -((M 0)⁻¹ * (U * (M 0)⁻¹)) := by
    rw [← Matrix.mul_assoc]
    exact add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans hleft)
  rwa [← hT']

/-- The density contracted against the two differentiated Christoffel symbols. -/
def weight (X : V) (i j : Axis) : ℝ := N X * vol X * inv X i j

private theorem along_spatial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : SpaceTime → F} {z : SpaceTime} (hf : DifferentiableAt ℝ f z) (k : Axis) :
    HasDerivAt (fun r : ℝ => f (z + r • direction k)) (spatialD f z k) 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • direction k) (direction k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (direction k)).const_add z
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

/-- The coefficient K in the physical first-order curvature density is the
actual spatial derivative of the contravariant metric density. -/
theorem weight_spatial (X : SpaceTime → V) (hX : ContDiff ℝ ∞ X)
    (hd : ∀ z, 0 < (q (X z)).det) (z : SpaceTime) (k i j : Axis) :
    spatialD (fun z => weight (X z) i j) z k =
      Physical.K (X z) (spatialD X z) k i j := by
  let L : ℝ → SpaceTime := fun r => z + r • direction k
  let M : ℝ → Mat := fun r => q (X (L r))
  let U : Mat := q (spatialD X z k)
  have hL : L 0 = z := by simp [L]
  have h0 : M 0 = q (X z) := by simp [M, hL]
  have hu (r : ℝ) : IsUnit (M r).det := isUnit_iff_ne_zero.mpr (hd (L r)).ne'
  have ht := along_spatial (hX.differentiable (by simp) z) k
  have he (a : Fin 10) : HasDerivAt (fun r => X (L r) a) (spatialD X z k a) 0 :=
    (EuclideanSpace.proj a : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 ht
  have hN : HasDerivAt (fun r => N (X (L r))) (N (spatialD X z k)) 0 := he 6
  have hM : MatrixTangent M U := fun a b => (he (index a b)).div_const _
  have hsm : ContDiff ℝ ∞ (fun r => X (L r)) := hX.comp (by dsimp [L]; fun_prop)
  have hI := tangent_inv hM hu (fun a b =>
    (cd_inv hsm.contDiffAt (hd (L 0)) a b).differentiableAt (by simp))
  have hD := tangent_det hM (hu 0)
  have hV := hD.sqrt (hd (L 0)).ne'
  let tracePart := ∑ a, ∑ b, inv (X z) a b * U a b
  have hsym (a b : I) : U b a = U a b :=
    congrFun (congrFun (q_symmetric (spatialD X z k)) a) b
  have htrace : ((M 0)⁻¹ * U).trace = tracePart := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tracePart, inv, h0]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hsym b a]
  have hv : 0 < vol (X z) := Real.sqrt_pos.mpr (hd z)
  have hsq : vol (X z) ^ 2 = (q (X z)).det := Real.sq_sqrt (hd z).le
  have hv' : HasDerivAt (fun r => vol (X (L r))) (vol (X z) * tracePart / 2) 0 := by
    apply hV.congr_deriv
    rw [htrace, h0]
    change (q (X z)).det * tracePart / (2 * vol (X z)) = _
    rw [← hsq]
    field_simp [hv.ne']
  have hi' : HasDerivAt (fun r => inv (X (L r)) i j)
      (-(∑ a, ∑ b, inv (X z) i a * U a b * inv (X z) b j)) 0 := by
    apply (hI i j).congr_deriv
    simp only [h0, Matrix.neg_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc, inv]
  have hW := (hN.fun_mul hv').fun_mul hi'
  have hactual := along_spatial
    ((((cd_N hX.contDiffAt).mul (cd_vol hX.contDiffAt (hd z))).mul
      (cd_inv hX.contDiffAt (hd z) i j)).differentiableAt (by simp)) k
  change spatialD (fun z => N (X z) * vol (X z) * inv (X z) i j) z k = _
  rw [hactual.unique hW]
  simp only [hL, K, tracePart, U]
  ring

end EMKG.Full.Geometry
