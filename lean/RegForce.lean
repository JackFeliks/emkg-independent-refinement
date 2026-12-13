import RegError
import RegScatter

/-! The residual of the translated error comparison combines the exact
Hamiltonian rectangle with one translation of the original residual. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative
open Repair.ProductWords (axis)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {n : ℕ}

private theorem force_sum (h : ℝ) (u w : Phase (Grid n)) :
    defectSq (moves n) h (u-w) ≤
      2 * (defectSq (moves n) h u + defectSq (moves n) h w) := by
  unfold defectSq mass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖J (moves n) h i u‖ - ‖J (moves n) h i w‖)]

private theorem force_scale {A B P S G R Y M h : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hM : 0 ≤ M) (hG : G ≤ (B*h^2)^2 * M)
    (hR : R ≤ M * (P*h^3)^2)
    (hY : Y ≤ A * (h^2 * G + S)) :
    2 * (Y + R) ≤ 2*(A*(B^2+1)+P^2)*(M*(h^3)^2 + S) := by
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (hY.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hG (sq_nonneg h)) (le_refl S)) hA)) hR)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  linarith only [mul_nonneg hA (mul_nonneg hM (sq_nonneg (h^3))),
    mul_nonneg (mul_nonneg hA (sq_nonneg B)) hS, mul_nonneg (sq_nonneg P) hS]

theorem partner_force (U : Region) (κ e μ C P B : ℝ) (he : e ≠ 0) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (h : ℝ) (i : Fin 3) (x v a b d g : Phase (Grid n)),
      0 < h → Inside (moves n) h U x → Inside (moves n) h U v →
      Inside (moves n) h U (partner i x v) → EdgeRegular (moves n) h C v →
      (∀ j z, ‖J (moves n) h (moves n j z) (translate (axis (n+1) i) v - v) -
        J (moves n) h z (translate (axis (n+1) i) v - v)‖ ≤ P*h^2) →
      observedRms (moves n) h (x-v) ≤ B*h^2 →
      Canonical (H (moves n) h κ e μ) omega x a →
      Canonical (H (moves n) h κ e μ) omega v b →
      (∀ z, ‖J (moves n) h z (translate (axis (n+1) i) (d-b) - (d-b))‖ ≤ P*h^3) →
      Canonical (H (moves n) h κ e μ) omega (partner i x v) g →
      defectSq (moves n) h (partner i a d - g) ≤ K * ((Fintype.card (Grid n):ℝ)*(h^3)^2 +
        ∑ j, defectSq (moves n) h (x - partner j x v)) := by
  obtain ⟨A,hA,rect⟩ := velocity_rectangle U κ e μ (C+P) he (add_nonneg hC hP)
  refine ⟨2*(A*(B^2+1)+P^2),by positivity,?_⟩
  intro n h i x v a b d g hh hx hv hw edge mix rms ha hb res hg
  let r := axis (n+1) i
  have undo : translate r v + translate r (x-v) = translate r x := by
    rw [← map_add,add_sub_cancel]
  have dp := fun j => (partner_edge i edge j).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP) hh.le)
  have dq := fun j z => (edge j z).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP) hh.le)
  have dz := fun j z => (mix j z).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (sq_nonneg h))
  have mass := rect h (translate r v) v (translate r (x-v)) (translate r a) g (translate r b) b
    hh (by rw [undo]; exact translate_inside _ hx) hw (translate_inside _ hv) hv dp dq dz
    (by rw [undo]; exact translate_canonical r hh.ne' he ha) hg (translate_canonical r hh.ne' he hb) hb
  rw [translate_defectSq,partner_mass] at mass
  have G : defectSq (moves n) h (x-v) ≤ (B*h^2)^2 * (Fintype.card (Grid n) : ℝ) :=
    (observed_sq_iff _ _ _ (by positivity : 0 ≤ B*h^2)).mp rms
  have R : defectSq (moves n) h (translate r (d-b) - (d-b)) ≤
      (Fintype.card (Grid n) : ℝ) * (P*h^3)^2 := by
    have bd := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (res j) 2
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at bd
    exact bd
  have eq : partner i a d - g =
      (translate r a - g - translate r b + b) - (translate r (d-b) - (d-b)) := by
    unfold r partner
    simp only [map_sub]
    abel
  rw [eq]
  exact (force_sum h _ _).trans (force_scale hA
    (Finset.sum_nonneg fun _ _ => obs_nonneg _ _ _) (by positivity) G R mass)

#print axioms partner_force
end EMKG.Full.Selector
