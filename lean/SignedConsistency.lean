import Transfer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
The physical grid, its translations, and the forward quotients with
denominator h are fixed. Only the signed parameter t in the family f t
varies. The criterion requires a smooth family produced by the application
and uniform second derivative bounds on its nine observed components.
-/

noncomputable section
namespace EMKG.Full
open Set Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parameter derivative is taken with the observation held fixed. -/
def SignedSecond (h A : ℝ) (F : ℝ → E) : Prop :=
  ∀ t ∈ Icc (-h) h, ContDiffAt ℝ 2 F t ∧ ‖deriv (deriv F) t‖ ≤ A

def signedError (h : ℝ) (F : ℝ → E) : E :=
  (2:ℝ)⁻¹ • (F h + F (-h)) - F 0

/-- Two applications of the mean-value bound after removing the tangent.
The two linear terms cancel exactly in the arithmetic mean. -/
theorem signed_average {h A : ℝ} {F : ℝ → E} (hh : 0 ≤ h) (hf : SignedSecond h A F) :
    ‖signedError h F‖ ≤ A * h^2 := by
  have hz : (0 : ℝ) ∈ Icc (-h) h := ⟨neg_nonpos.mpr hh, hh⟩
  have hA := (norm_nonneg _).trans (hf 0 hz).2
  have hd (t : ℝ) (ht : t ∈ Icc (-h) h) : DifferentiableAt ℝ (deriv F) t := by
    have hc : ContDiffAt ℝ 1 (deriv F) t := (hf t ht).1.derivWithin (by norm_num)
    exact hc.differentiableAt one_ne_zero
  have hl (t : ℝ) (ht : t ∈ Icc (-h) h) : ‖deriv F t - deriv F 0‖ ≤ A * h := by
    have h₁ := (convex_Icc (-h) h).norm_image_sub_le_of_norm_deriv_le hd
      (fun s hs => (hf s hs).2) hz ht
    rw [sub_zero, Real.norm_eq_abs] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hA)
  let R (t : ℝ) := F t - t • deriv F 0
  have hr (t : ℝ) (ht : t ∈ Icc (-h) h) :
      HasDerivWithinAt R (deriv F t - deriv F 0) (Icc (-h) h) t := by
    have H := ((hf t ht).1.differentiableAt (by norm_num)).hasDerivAt
    simpa only [R, one_smul] using!
      (H.fun_sub ((hasDerivAt_id' t).smul_const (deriv F 0))).hasDerivWithinAt
        (s := Icc (-h) h)
  have he (t : ℝ) (ht : t ∈ Icc (-h) h) : ‖R t - R 0‖ ≤ A * h^2 := by
    have h₁ := (convex_Icc (-h) h).norm_image_sub_le_of_norm_hasDerivWithin_le hr hl hz ht
    rw [sub_zero, Real.norm_eq_abs] at h₁
    rw [sq, ← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (mul_nonneg hA hh))
  have hs : signedError h F = (2:ℝ)⁻¹ • ((R h - R 0) + (R (-h) - R 0)) := by
    unfold signedError R
    module
  have hm := neg_le_self hh
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [norm_add_le (R h - R 0) (R (-h) - R 0),
    he h (right_mem_Icc.mpr hm), he (-h) (left_mem_Icc.mpr hm)]

private theorem signed_step (h : ℝ) (F G : ℝ → E) :
    h⁻¹ • (signedError h F - signedError h G) =
      signedError h (fun t => h⁻¹ • (F t - G t)) := by
  unfold signedError
  module

end

variable {G : Type} (T : Shifts G) (h : ℝ)

/-- The three divided projections are taken at physical spacing h even
when the signed parameter is zero or negative. -/
structure SignedData (f : ℝ → Phase G) (A : ℝ) : Prop where
  config : ∀ x, SignedSecond h A (fun t => (f t).1.1 x)
  momentum : ∀ x, SignedSecond h A (fun t => (f t).1.2 x)
  link : ∀ i x, SignedSecond h A (fun t => (f t).2.1.1 i x)
  scalar : ∀ x, SignedSecond h A (fun t => (f t).2.1.2 x)
  electric : ∀ i x, SignedSecond h A (fun t => (f t).2.2.1 i x)
  scalarMomentum : ∀ x, SignedSecond h A (fun t => (f t).2.2.2 x)
  dConfig : ∀ i x, SignedSecond h A (fun t => h⁻¹ • ((f t).1.1 (T i x) - (f t).1.1 x))
  dLink : ∀ i j x, SignedSecond h A
    (fun t => h⁻¹ • ((f t).2.1.1 j (T i x) - (f t).2.1.1 j x))
  dScalar : ∀ i x, SignedSecond h A
    (fun t => h⁻¹ • ((f t).2.1.2 (T i x) - (f t).2.1.2 x))

/-- The signed representation and its regularity are hypotheses. -/
def SignedBound (y : Phase G) (A : ℝ) : Prop :=
  ∃ f : ℝ → Phase G, y = (2:ℝ)⁻¹ • (f h + f (-h)) - f 0 ∧ SignedData T h f A

set_option maxHeartbeats 1500000 in
theorem signed_first_bound (y : Phase G) (A : ℝ) (hh : 0 ≤ h)
    (hs : SignedBound T h y A) : FirstBound T h y A := by
  obtain ⟨f, rfl, hf⟩ := hs
  constructor
  · exact fun x => signed_average hh (hf.config x)
  · exact fun x => signed_average hh (hf.momentum x)
  · intro i x
    rw [← Real.norm_eq_abs]
    exact signed_average hh (hf.link i x)
  · exact fun x => signed_average hh (hf.scalar x)
  · intro i x
    rw [← Real.norm_eq_abs]
    exact signed_average hh (hf.electric i x)
  · exact fun x => signed_average hh (hf.scalarMomentum x)
  · intro i x
    change ‖h⁻¹ • (signedError h (fun t => (f t).1.1 (T i x)) -
      signedError h (fun t => (f t).1.1 x))‖ ≤ _
    rw [signed_step]
    exact signed_average hh (hf.dConfig i x)
  · intro i j x
    rw [← Real.norm_eq_abs, div_eq_inv_mul]
    change ‖h⁻¹ • (signedError h (fun t => (f t).2.1.1 j (T i x)) -
      signedError h (fun t => (f t).2.1.1 j x))‖ ≤ _
    rw [signed_step]
    exact signed_average hh (hf.dLink i j x)
  · intro i x
    change ‖h⁻¹ • (signedError h (fun t => (f t).2.1.2 (T i x)) -
      signedError h (fun t => (f t).2.1.2 x))‖ ≤ _
    rw [signed_step]
    exact signed_average hh (hf.dScalar i x)

#print axioms signed_average
#print axioms signed_first_bound
end EMKG.Full
