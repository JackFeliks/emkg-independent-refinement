import Gravity
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Transport of the principal forms by an invertible spatial frame

Let E be any real invertible three by three matrix and I its inverse.
The metric is q = Eᵀ E. Positive lapse and arbitrary (oblique) covectors
are allowed. This formalizes the canonical change of slots used in §3,
the metric normalization of the kinetic polynomial, and transport of
the frozen identities proved in Gravity.lean. The transformed principal
forms are defined by pullback. This file does not identify a general
coordinate curvature stencil with that pullback by a second variation.
-/

noncomputable section

namespace Repair.Frame
open Matrix Repair.Gravity

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec := Fin 3 → ℝ

structure Chart where
  E : Mat
  I : Mat
  EI : E * I = 1
  IE : I * E = 1
  N : ℝ
  pos : 0 < N

def metric (F : Chart) := F.Eᵀ * F.E
def inverseMetric (F : Chart) := F.I * F.Iᵀ

theorem metric_inverse (F : Chart) : metric F * inverseMetric F = 1 := by
  unfold metric inverseMetric
  rw [← Matrix.mul_assoc, Matrix.mul_assoc F.Eᵀ F.E, F.EI, Matrix.mul_one,
    ← Matrix.transpose_mul, F.IE, Matrix.transpose_one]

theorem inverse_metric (F : Chart) : inverseMetric F * metric F = 1 := by
  unfold metric inverseMetric
  rw [← Matrix.mul_assoc, Matrix.mul_assoc F.I F.Iᵀ, ← Matrix.transpose_mul,
    F.EI, Matrix.transpose_one, Matrix.mul_one, F.IE]

def tensor (X : Jet) : Mat :=
  !![X.xx, X.xy, X.xz; X.xy, X.yy, X.yz; X.xz, X.yz, X.zz]

def shift (X : Jet) : Vec := ![X.u, X.v, X.w]

def pack (U : Mat) (n : ℝ) (u : Vec) : Jet :=
  ⟨U 0 0, U 1 1, U 2 2, U 0 1, U 0 2, U 1 2, n, u 0, u 1, u 2⟩

theorem tensor_symm (X : Jet) : (tensor X)ᵀ = tensor X := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem pack_tensor (X : Jet) : pack (tensor X) X.n (shift X) = X := by rfl

theorem shift_pack (U : Mat) (n : ℝ) (u : Vec) : shift (pack U n u) = u := by
  funext i
  fin_cases i <;> rfl

theorem tensor_pack {U : Mat} (h : Uᵀ = U) (n : ℝ) (u : Vec) :
    tensor (pack U n u) = U := by
  have e (i j : Fin 3) : U j i = U i j := congrArg (fun M => M i j) h
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact e _ _

theorem tensor_congruence (D : Mat) (X : Jet) (n : ℝ) (u : Vec) :
    tensor (pack (Dᵀ * tensor X * D) n u) = Dᵀ * tensor X * D := by
  apply tensor_pack
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, tensor_symm, Matrix.mul_assoc]

theorem pair_formula (X P : Jet) :
    pair X P = (tensor X * tensor P).trace + X.n * P.n + shift X ⬝ᵥ shift P := by
  simp [pair, tensor, shift, Matrix.trace, dotProduct, Fin.sum_univ_three]
  ring

def toFrame (F : Chart) (X : Jet) : Jet :=
  pack (F.Iᵀ * tensor X * F.I) (X.n / F.N) (F.N⁻¹ • (F.E *ᵥ shift X))

def fromFrame (F : Chart) (U : Jet) : Jet :=
  pack (F.Eᵀ * tensor U * F.E) (F.N * U.n) (F.N • (F.I *ᵥ shift U))

def dual (F : Chart) (P : Jet) : Jet :=
  pack (F.E * tensor P * F.Eᵀ) (F.N * P.n) (F.N • (F.Iᵀ *ᵥ shift P))

theorem dual_tensor (F : Chart) (P : Jet) :
    tensor (dual F P) = F.E * tensor P * F.Eᵀ := by
  apply tensor_pack
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, tensor_symm, Matrix.mul_assoc]

theorem undo_congruence (D C U : Mat) (h : C * D = 1) :
    Dᵀ * (Cᵀ * U * C) * D = U := by
  rw [← Matrix.mul_assoc Dᵀ, ← Matrix.mul_assoc Dᵀ, ← Matrix.transpose_mul, h,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

theorem to_from (F : Chart) (U : Jet) : toFrame F (fromFrame F U) = U := by
  have hN := F.pos.ne'
  unfold toFrame fromFrame
  rw [tensor_congruence, undo_congruence _ _ _ F.EI, shift_pack, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, F.EI, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hN, one_smul]
  change pack (tensor U) (F.N * U.n / F.N) (shift U) = U
  rw [mul_div_cancel_left₀ _ hN, pack_tensor]

theorem from_to (F : Chart) (X : Jet) : fromFrame F (toFrame F X) = X := by
  have hN := F.pos.ne'
  unfold fromFrame toFrame
  rw [tensor_congruence, undo_congruence _ _ _ F.IE, shift_pack, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, F.IE, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hN, one_smul]
  change pack (tensor X) (F.N * (X.n / F.N)) (shift X) = X
  rw [mul_div_cancel₀ _ hN, pack_tensor]

theorem tensor_pair (F : Chart) (Q P : Mat) :
    ((F.Iᵀ * Q * F.I) * (F.E * P * F.Eᵀ)).trace = (Q * P).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (F.Iᵀ * Q) F.I F.E,
    F.IE, Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc F.Eᵀ F.Iᵀ,
    ← Matrix.transpose_mul, F.IE, Matrix.transpose_one, Matrix.one_mul]

/-- The transformation of momenta is the inverse transpose of the tangent map. -/
theorem canonical_pair (F : Chart) (X P : Jet) :
    pair (toFrame F X) (dual F P) = pair X P := by
  rw [pair_formula, pair_formula X P, dual_tensor]
  unfold toFrame dual
  rw [tensor_congruence, tensor_pair, shift_pack, shift_pack, smul_dotProduct,
    dotProduct_smul, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    F.IE, Matrix.one_mulVec, dotProduct_comm (shift P) (shift X)]
  change (tensor X * tensor P).trace + X.n / F.N * (F.N * P.n) +
    F.N⁻¹ * (F.N * (shift X ⬝ᵥ shift P)) = _
  have hN := F.pos.ne'
  field_simp

open scoped MatrixOrder in
/-- Each real positive definite metric and positive lapse admits such a frame. -/
theorem chart_exists {q : Mat} (hq : q.PosDef) {N : ℝ} (hN : 0 < N) :
    ∃ F : Chart, metric F = q ∧ F.N = N := by
  obtain ⟨E, hE⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq.posSemidef.nonneg
  have hu : IsUnit E :=
    isUnit_of_mul_isUnit_right (show IsUnit (star E * E) by rw [← hE]; exact hq.isUnit)
  obtain ⟨e, he⟩ := hu
  refine ⟨⟨e.val, (e⁻¹).val, e.val_inv, e.inv_val, N, hN⟩, ?_, rfl⟩
  change e.valᵀ * e.val = q
  rw [he, hE, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

def direction (w : Vec) : Dir := ⟨w 0, w 1, w 2⟩

def covector (F : Chart) (l : Vec) := direction (F.Iᵀ *ᵥ l)

theorem direction_dot (u w : Vec) : dot (direction u) (direction w) = u ⬝ᵥ w := by
  simp only [direction, dot, dotProduct, Fin.sum_univ_three]

theorem covector_sq (F : Chart) (l : Vec) :
    dot (covector F l) (covector F l) = l ⬝ᵥ inverseMetric F *ᵥ l := by
  unfold covector inverseMetric
  rw [direction_dot, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]

theorem trace_formula (P : Jet) : tr P = (tensor P).trace := by
  simp [tr, tensor, Matrix.trace, Fin.sum_univ_three]

theorem tensor_sq (P : Jet) : tensorSq P = (tensor P * tensor P).trace := by
  simp [tensorSq, tensor, Matrix.trace, Fin.sum_univ_three]
  ring

theorem dual_trace (F : Chart) (P : Jet) :
    tr (dual F P) = (metric F * tensor P).trace := by
  rw [trace_formula, dual_tensor, Matrix.trace_mul_cycle, metric]

theorem dual_sq (F : Chart) (P : Jet) :
    tensorSq (dual F P) = (metric F * tensor P * (metric F * tensor P)).trace := by
  rw [tensor_sq, dual_tensor, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [metric, Matrix.mul_assoc]

theorem dual_shift_sq (F : Chart) (P : Jet) :
    (dual F P).u ^ 2 + (dual F P).v ^ 2 + (dual F P).w ^ 2 =
    F.N ^ 2 * (shift P ⬝ᵥ inverseMetric F *ᵥ shift P) := by
  have h (X : Jet) : X.u ^ 2 + X.v ^ 2 + X.w ^ 2 = shift X ⬝ᵥ shift X := by
    simp [shift, dotProduct, Fin.sum_univ_three, sq]
  rw [h, dual, shift_pack, smul_dotProduct, dotProduct_smul, Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, inverseMetric, smul_eq_mul, smul_eq_mul]
  ring

/-- The normalized momentum polynomial is the physical kinetic expression
divided by κN/v. Both lapse and shift momenta are included. -/
theorem kinetic_covariance (F : Chart) (P : Jet) :
    kineticDensity (dual F P) =
    (metric F * tensor P * (metric F * tensor P)).trace -
      (metric F * tensor P).trace ^ 2 / 2 -
      F.N * P.n * (metric F * tensor P).trace / 2 + (F.N * P.n) ^ 2 / 8 -
      F.N ^ 2 * (shift P ⬝ᵥ inverseMetric F *ᵥ shift P) / 2 := by
  rw [kineticDensity, dual_sq, dual_trace, dual_shift_sq]
  rfl

/-! ## Moving the normalized principal forms back to the physical variables -/

def inverseForm (F : Chart) (v κ : ℝ) (Y X : Jet) :=
  v / (κ * F.N) * pair (toFrame F Y) (T (toFrame F X))

def curvatureForm (F : Chart) (v κ : ℝ) (l : Vec) (Y X : Jet) :=
  F.N * v / κ * pair (toFrame F Y) (curvatureAction (covector F l) (toFrame F X))

def gauge (F : Chart) (l : Vec) (X : Jet) :=
  fromFrame F (scale F.N (A (covector F l) (toFrame F X)))

theorem pair_scale_right (X Y : Jet) (s : ℝ) :
    pair X (T (scale s Y)) = s * pair X (T Y) := by
  simp only [pair, T, scale, tr]
  ring

theorem pair_scale_left (X Y : Jet) (s : ℝ) :
    pair (scale s X) (T Y) = s * pair X (T Y) := by
  simp only [pair, scale]
  ring

theorem skew_physical (F : Chart) (v κ : ℝ) (l : Vec) (Y X : Jet) :
    inverseForm F v κ Y (gauge F l X) = -inverseForm F v κ X (gauge F l Y) := by
  unfold inverseForm gauge
  rw [to_from, to_from, pair_scale_right, pair_scale_right, skew]
  ring

/-- All factors of the lapse, volume and coupling are retained, and
the wave speed is computed with the inverse spatial metric. -/
theorem matching_physical (F : Chart) (v κ : ℝ) (hκ : κ ≠ 0) (l : Vec) (Y X : Jet) :
    curvatureForm F v κ l Y X -
      inverseForm F v κ (gauge F l Y) (gauge F l X) =
    F.N ^ 2 * (l ⬝ᵥ inverseMetric F *ᵥ l) * inverseForm F v κ Y X := by
  have hN := F.pos.ne'
  have hm := matching_bilinear (covector F l) (toFrame F X) (toFrame F Y)
  rw [covector_sq, sub_eq_iff_eq_add] at hm
  unfold curvatureForm inverseForm gauge
  rw [to_from, to_from, pair_scale_left, pair_scale_right, hm]
  field_simp
  ring

/-! ## Eliminating the frame from the physical symbols -/

def raisedTrace (F : Chart) (X : Jet) := (inverseMetric F * tensor X).trace
def raisedSq (F : Chart) (X : Jet) :=
  (inverseMetric F * tensor X * (inverseMetric F * tensor X)).trace

def lowered (F : Chart) (X : Jet) (l : Vec) := tensor X *ᵥ (inverseMetric F *ᵥ l)

theorem frame_trace (F : Chart) (X : Jet) :
    tr (toFrame F X) = raisedTrace F X := by
  rw [trace_formula, toFrame, tensor_congruence, Matrix.trace_mul_cycle, raisedTrace, inverseMetric]

theorem frame_sq (F : Chart) (X : Jet) :
    tensorSq (toFrame F X) = raisedSq F X := by
  rw [tensor_sq, toFrame, tensor_congruence, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [raisedSq, inverseMetric, Matrix.mul_assoc]

theorem frame_shift_sq (F : Chart) (X : Jet) :
    (toFrame F X).u ^ 2 + (toFrame F X).v ^ 2 + (toFrame F X).w ^ 2 =
      (shift X ⬝ᵥ metric F *ᵥ shift X) / F.N ^ 2 := by
  have h (U : Jet) : U.u ^ 2 + U.v ^ 2 + U.w ^ 2 = shift U ⬝ᵥ shift U := by
    simp [shift, dotProduct, Fin.sum_univ_three, sq]
  rw [h, toFrame, shift_pack, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, metric, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [div_eq_mul_inv]
  ring

theorem inverse_diagonal (F : Chart) (v κ : ℝ) (X : Jet) :
    inverseForm F v κ X X = v / (κ * F.N) *
      (raisedSq F X / 2 - (raisedTrace F X) ^ 2 / 4 - X.n / F.N * raisedTrace F X +
       (X.n / F.N) ^ 2 - (shift X ⬝ᵥ metric F *ᵥ shift X) / F.N ^ 2) := by
  rw [inverseForm, repair_form, frame_sq, frame_trace, frame_shift_sq]
  rfl

theorem mul_direction (X : Jet) (l : Vec) :
    Repair.Gravity.mul X (direction l) = direction (tensor X *ᵥ l) := by
  simp [Repair.Gravity.mul, direction, tensor, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem frame_mul (F : Chart) (X : Jet) (l : Vec) :
    Repair.Gravity.mul (toFrame F X) (covector F l) = covector F (lowered F X l) := by
  unfold covector lowered inverseMetric
  rw [mul_direction, toFrame, tensor_congruence]
  simp only [← Matrix.mulVec_mulVec]

theorem covector_pair (F : Chart) (l r : Vec) :
    dot (covector F l) (covector F r) = l ⬝ᵥ inverseMetric F *ᵥ r := by
  unfold covector inverseMetric
  rw [direction_dot, dotProduct_comm, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]

set_option maxHeartbeats 3000000 in
theorem curvature_quadratic (l : Dir) (X : Jet) :
    pair X (curvatureAction l X) = B₀ l X + 2 * X.n *
      (dot l (Repair.Gravity.mul X l) - dot l l * tr X) := by
  simp only [pair, curvatureAction, B₀, dot, Repair.Gravity.mul, tensorSq, tr]
  ring

theorem curvature_diagonal (F : Chart) (v κ : ℝ) (l : Vec) (X : Jet) :
    curvatureForm F v κ l X X = F.N * v / κ *
      ((l ⬝ᵥ inverseMetric F *ᵥ l) * (raisedSq F X - (raisedTrace F X) ^ 2) / 2 -
       (lowered F X l ⬝ᵥ inverseMetric F *ᵥ lowered F X l) +
       raisedTrace F X * (l ⬝ᵥ inverseMetric F *ᵥ lowered F X l) +
       2 * (X.n / F.N) * ((l ⬝ᵥ inverseMetric F *ᵥ lowered F X l) -
         (l ⬝ᵥ inverseMetric F *ᵥ l) * raisedTrace F X)) := by
  simp only [curvatureForm, curvature_quadratic, B₀, frame_mul, covector_pair, frame_sq, frame_trace]
  rfl

theorem gauge_tensor_normal (s : ℝ) (l : Vec) (X : Jet) :
    tensor (scale s (A (direction l) X)) =
      s • (vecMulVec l (shift X) + vecMulVec (shift X) l) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [tensor, scale, A, direction, shift] <;> left <;> ring

theorem gauge_tensor (F : Chart) (l : Vec) (X : Jet) :
    tensor (gauge F l X) =
      vecMulVec l (metric F *ᵥ shift X) + vecMulVec (metric F *ᵥ shift X) l := by
  unfold gauge fromFrame covector
  rw [tensor_congruence, gauge_tensor_normal, toFrame, shift_pack, Matrix.vecMulVec_smul,
    Matrix.smul_vecMulVec, ← smul_add, smul_smul, mul_inv_cancel₀ F.pos.ne', one_smul,
    Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul, F.IE, Matrix.transpose_one,
    Matrix.one_mulVec, metric]

theorem gauge_shift_normal (s : ℝ) (l : Vec) (X : Jet) :
    shift (scale s (A (direction l) X)) =
      s • (tensor X *ᵥ l - (tr X / 2 + X.n) • l) := by
  funext i
  fin_cases i <;> simp [shift, scale, A, direction, Repair.Gravity.mul, tensor,
    dotProduct, Fin.sum_univ_three] <;> left <;> rfl

theorem gauge_shift (F : Chart) (l : Vec) (X : Jet) :
    shift (gauge F l X) = F.N ^ 2 •
      (inverseMetric F *ᵥ lowered F X l -
      (raisedTrace F X / 2 + X.n / F.N) • (inverseMetric F *ᵥ l)) := by
  unfold gauge fromFrame covector
  rw [shift_pack, gauge_shift_normal, Matrix.mulVec_smul, smul_smul, ← sq,
    Matrix.mulVec_sub, Matrix.mulVec_smul, frame_trace, toFrame, tensor_congruence]
  simp only [lowered, inverseMetric, ← Matrix.mulVec_mulVec, pack]

theorem gauge_lapse (F : Chart) (l : Vec) (X : Jet) : (gauge F l X).n = 0 := by
  simp [gauge, fromFrame, pack, scale, A]

#print axioms chart_exists
#print axioms metric_inverse
#print axioms inverse_metric
#print axioms to_from
#print axioms from_to
#print axioms canonical_pair
#print axioms covector_sq
#print axioms kinetic_covariance
#print axioms skew_physical
#print axioms matching_physical

#print axioms inverse_diagonal
#print axioms curvature_diagonal
#print axioms gauge_tensor
#print axioms gauge_shift
#print axioms gauge_lapse

end Repair.Frame
