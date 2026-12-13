import Mathlib.Analysis.ODE.ExistUnique

/-! Bounded Lipschitz fields on a fixed grid. Use an enlarged time interval
so both endpoints carry honest two-sided derivatives. -/
noncomputable section
namespace EMKG.Full
open Set Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem bounded_slab (F : E → E) (K B : ℝ≥0) (hl : LipschitzWith K F)
    (hb : ∀ x, ‖F x‖ ≤ (B : ℝ)) (y : E) (τ : ℝ) (ht : 0 ≤ τ) :
    ∃ u : ℝ → E, u 0 = y ∧ ∀ t ∈ Icc 0 τ, HasDerivAt u (F (u t)) t := by
  let a : ℝ≥0 := ⟨B * (τ+1), by positivity⟩
  let t₀ : Icc (-1:ℝ) (τ+1) := ⟨0,by constructor <;> linarith⟩
  have H : IsPicardLindelof (fun _ : ℝ => F) t₀ y a 0 B K := by
    refine ⟨fun _ _ => hl.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ x _ => hb x, ?_⟩
    change (B : ℝ) * max (τ+1-0) (0-(-1)) ≤ (B : ℝ) * (τ+1) - (↑(0:ℝ≥0) : ℝ)
    rw [NNReal.coe_zero, sub_zero, sub_zero, max_eq_left (by linarith)]
  obtain ⟨u,hy,hu⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨u,hy,?_⟩
  intro t h
  have hm : t ∈ Ioo (-1:ℝ) (τ+1) := ⟨by linarith [h.1], by linarith [h.2]⟩
  exact (hu t (Ioo_subset_Icc_self hm)).hasDerivAt (Icc_mem_nhds hm.1 hm.2)

omit [CompleteSpace E] in
theorem slab_unique (F : E → E) (K : ℝ≥0) (hl : LipschitzWith K F)
    (u v : ℝ → E) (τ : ℝ)
    (hu : ∀ t ∈ Icc 0 τ, HasDerivAt u (F (u t)) t)
    (hv : ∀ t ∈ Icc 0 τ, HasDerivAt v (F (v t)) t)
    (h0 : u 0 = v 0) : EqOn u v (Icc 0 τ) := by
  have H := dist_le_of_trajectories_ODE (v := fun _ => F) (a := 0) (b := τ) (fun _ => hl)
    (fun s hs => (hu s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => (hv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (dist_le_zero.mpr h0)
  intro t ht
  exact dist_le_zero.mp (by simpa only [zero_mul] using H t ht)

#print axioms bounded_slab
#print axioms slab_unique
end EMKG.Full
