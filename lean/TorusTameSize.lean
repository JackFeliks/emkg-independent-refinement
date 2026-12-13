import TorusBase

/-! Squared bounds for individual jets. Each low jet is controlled in
sup norm, all jets are controlled in normalized discrete L². -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m k p q : ℕ} {B C D : ℝ} {a : Grid n → E →L[ℝ] F} {u : Grid n → E}
namespace Tame

structure Size (n m p : ℕ) (B C : ℝ) (u : Grid n → E) : Prop where
  avg : mass n u ≤ C * B
  low : p ≤ m - 4 → ∀ x, ‖u x‖ ^ 2 ≤ C

def Control (n m k p : ℕ) (B C : ℝ) (u : Grid n → E) : Prop :=
  ∀ w : List Axis, w.length ≤ k → w.length + p ≤ m →
    Size n m (w.length + p) B C (jet n w u)

theorem mean_le {f g : Grid n → ℝ} (h : ∀ x, f x ≤ g x) :
    mean n f ≤ mean n g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

theorem mean_const (n : ℕ) (c : ℝ) : mean n (fun _ => c) = c := by
  have H : (Fintype.card (Grid n) : ℝ) ≠ 0 := by positivity
  simp only [mean, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ H]

theorem mean_smul (c : ℝ) (f : Grid n → ℝ) :
    mean n (fun x => c * f x) = c * mean n f := by
  simp only [mean,← Finset.mul_sum,mul_left_comm c]

theorem mean_plus (f g : Grid n → ℝ) :
    mean n (fun x => f x + g x) = mean n f + mean n g := by
  simp only [mean,Finset.sum_add_distrib,mul_add]

omit [NormedSpace ℝ E] in
theorem Size.weak (h : Size n m p B C u) (hb : 0 ≤ B) (hcd : C ≤ D) :
    Size n m p B D u :=
  ⟨h.avg.trans (mul_le_mul_of_nonneg_right hcd hb),fun l x => (h.low l x).trans hcd⟩

omit [NormedSpace ℝ E] in
theorem Size.perm (h : Size n m p B C u) (σ : Equiv.Perm (Grid n)) :
    Size n m p B C (u ∘ σ) := by
  refine ⟨?_,fun l x => h.low l (σ x)⟩
  have E := Equiv.sum_comp σ (fun y => ‖u y‖ ^ 2)
  unfold mass mean
  simp only [Function.comp_apply]
  rw [E]
  exact h.avg

theorem Size.times (h : Size n m p B C u) {r : ℝ} (hr : |r| ≤ 1) :
    Size n m p B C (fun x => r • u x) := by
  have H (x) : ‖r • u x‖^2 ≤ ‖u x‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hr
  exact ⟨(mean_le H).trans h.avg,fun l x => (H x).trans (h.low l x)⟩

omit [NormedSpace ℝ E] in
theorem Size.plus {v : Grid n → E} (h : Size n m p B C u) (g : Size n m p B C v) :
    Size n m p B (4*C) (fun x => u x + v x) := by
  have A (x) : ‖u x + v x‖ ^ 2 ≤ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖u x‖ - ‖v x‖)])
  constructor
  · apply (mean_le A).trans
    rw [mean_smul,mean_plus]
    change 2 * (mass n u + mass n v) ≤ _
    linarith only [h.avg,g.avg]
  · intro l x
    linarith only [h.low l x,g.low l x,A x]

theorem Size.act (h : Size n m p B C a) (g : Size n m q B D u)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 8 ≤ m) (hp : p + q ≤ m+1) :
    Size n m (p+q) B (C*D) (fun x => a x (u x)) := by
  have A (x) : ‖a x (u x)‖ ^ 2 ≤ ‖a x‖^2 * ‖u x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((a x).le_opNorm _) _
  constructor
  · by_cases l : p ≤ m-4
    · have X (x) := (A x).trans (mul_le_mul_of_nonneg_right (h.low l x) (sq_nonneg _))
      apply (mean_le X).trans
      rw [mean_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left g.avg hc
    · have X (x) : ‖a x (u x)‖ ^ 2 ≤ D * ‖a x‖^2 := by
        rw [mul_comm D]
        exact (A x).trans (mul_le_mul_of_nonneg_left (g.low (by omega) x) (sq_nonneg _))
      apply (mean_le X).trans
      rw [mean_smul,mul_comm C,mul_assoc]
      exact mul_le_mul_of_nonneg_left h.avg hd
  · intro l x
    exact (A x).trans (mul_le_mul (h.low (by omega) x) (g.low (by omega) x) (sq_nonneg _) hc)

#print axioms Size.act

end Tame
end EMKG.Full.Geometry.Charged.Jets.Torus
