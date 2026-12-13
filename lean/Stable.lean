import Mathlib

/-! Uniform bounds for paired observations and their differences.
The index can include mesh size, position, time and difference word. -/
noncomputable section
namespace EMKG

def Stable {D E : Type*} [NormedAddCommGroup E] (δ : D → ℝ) (f : D → Bool → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d, (∀ b, ‖f d b‖ ≤ C) ∧ ‖f d true - f d false‖ ≤ C * δ d

namespace Stable
variable {D E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {δ : D → ℝ} {f g : D → Bool → E}

theorem of_bounds {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsize : ∀ d b, ‖f d b‖ ≤ A) (hdiff : ∀ d, ‖f d true - f d false‖ ≤ B * δ d)
    (hn : ∀ d, 0 ≤ δ d) : Stable δ f :=
  ⟨A+B, add_nonneg hA hB, fun d => ⟨fun b => (hsize d b).trans (le_add_of_nonneg_right hB),
    (hdiff d).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (hn d))⟩⟩

theorem const (a : E) (hn : ∀ d, 0 ≤ δ d) : Stable δ (fun _ _ => a) :=
  ⟨‖a‖, norm_nonneg _, fun d => ⟨fun _ => le_rfl, by
    rw [sub_self, norm_zero]; exact mul_nonneg (norm_nonneg _) (hn d)⟩⟩

theorem add (hf : Stable δ f) (hg : Stable δ g) : Stable δ (fun d b => f d b + g d b) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B, add_nonneg hA hB, fun d => ⟨fun b => (norm_add_le _ _).trans
    (add_le_add ((hf d).1 b) ((hg d).1 b)), ?_⟩⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf d).2 (hg d).2)

theorem neg (hf : Stable δ f) : Stable δ (fun d b => -f d b) := by
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨A,hA,fun d => ⟨fun b => by simpa using (hf d).1 b, ?_⟩⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact (hf d).2

theorem sub (hf : Stable δ f) (hg : Stable δ g) : Stable δ (fun d b => f d b - g d b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} [Fintype ι] {f : ι → D → Bool → E}
    (h : ∀ i, Stable δ (f i)) : Stable δ (fun d b => ∑ i, f i d b) := by
  unfold Stable at h
  choose C hC h using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun d => ⟨fun b => ?_, ?_⟩⟩
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i d).1 b)
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i d).2)

private theorem product {g : D → Bool → F} (hf : Stable δ f) (hg : Stable δ g)
    (op : E → F → G) (bound : ∀ a b, ‖op a b‖ ≤ ‖a‖ * ‖b‖)
    (split : ∀ a b c d, op a b - op c d = op (a-c) b + op c (b-d)) :
    Stable δ (fun d b => op (f d b) (g d b)) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A*B+A*B, by positivity, fun d => ⟨fun b => ?_, ?_⟩⟩
  · exact (bound _ _).trans ((mul_le_mul ((hf d).1 b) ((hg d).1 b) (norm_nonneg _) hA).trans
      (le_add_of_nonneg_right (mul_nonneg hA hB)))
  · rw [split]
    refine (norm_add_le _ _).trans ((add_le_add ((bound _ _).trans
      (mul_le_mul (hf d).2 ((hg d).1 true) (norm_nonneg _) ((norm_nonneg _).trans (hf d).2)))
      ((bound _ _).trans (mul_le_mul ((hf d).1 false) (hg d).2 (norm_nonneg _) hA))).trans_eq ?_)
    ring

theorem clm_apply [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : D → Bool → E →L[ℝ] F} {g : D → Bool → E} (hf : Stable δ f) (hg : Stable δ g) :
    Stable δ (fun d b => f d b (g d b)) := by
  refine product hf hg (fun a b => a b) (fun a b => a.le_opNorm b) ?_
  intro a b c d
  rw [sub_apply, map_sub]
  abel

theorem smul [NormedSpace ℝ E] {c : D → Bool → ℝ} (hc : Stable δ c) (hf : Stable δ f) :
    Stable δ (fun d b => c d b • f d b) := by
  refine product hc hf (· • ·) norm_smul_le ?_
  intro a b c d
  rw [sub_smul, smul_sub]
  abel

theorem mul {a b : D → Bool → ℝ} (ha : Stable δ a) (hb : Stable δ b) :
    Stable δ (fun d i => a d i * b d i) := ha.smul hb

theorem compose [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : Stable δ f)
    (φ : E → F) (S : Set E) (hc : IsCompact S) (hv : Convex ℝ S)
    (hs : ∀ x ∈ S, ContDiffAt ℝ 1 φ x) (hmem : ∀ d b, f d b ∈ S) (hn : ∀ d, 0 ≤ δ d) :
    Stable δ (fun d b => φ (f d b)) := by
  obtain ⟨C,hC,hf⟩ := hf
  have hd : ContDiffOn ℝ 1 φ S := fun x hx => (hs x hx).contDiffWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨L,hL⟩ := hd.exists_lipschitzOnWith one_ne_zero hv hc
  refine of_bounds (abs_nonneg A) (mul_nonneg L.coe_nonneg hC)
    (fun d b => (hA _ (hmem d b)).trans (le_abs_self _)) (fun d => ?_) hn
  rw [mul_assoc]
  exact (hL.norm_sub_le (hmem d true) (hmem d false)).trans
    (mul_le_mul_of_nonneg_left (hf d).2 L.coe_nonneg)

end Stable
end EMKG
#print axioms EMKG.Stable.compose
#print axioms EMKG.Stable.sum
#print axioms EMKG.Stable.clm_apply
#print axioms EMKG.Stable.smul
