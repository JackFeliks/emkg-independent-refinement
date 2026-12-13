import FieldRegularity

/-! Compactness of the zero-width slab makes the interior chart condition
uniform in time, position and every sufficiently small physical width. -/
noncomputable section
namespace EMKG.Full
open Set

theorem continuum_tube (U : Region) (f : Fields) (hf : RegularFields f) (τ : ℝ)
    (hi : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, fullProfile f (t,0,x) ∈ interior U.S) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ slabBox τ a, fullProfile f p ∈ interior U.S := by
  have ho : IsOpen (fullProfile f ⁻¹' interior U.S) :=
    isOpen_interior.preimage (fullProfile_smooth f hf).continuous
  have hzero : slabBox τ 0 ⊆ fullProfile f ⁻¹' interior U.S := by
    rintro ⟨t,h,x⟩ ⟨ht, ⟨h₁,h₂⟩, hx⟩
    have hh : h = 0 := le_antisymm h₂ h₁
    subst h
    exact hi t ht x hx
  obtain ⟨a, ha, hthick⟩ := (box_compact τ 0).exists_cthickening_subset_open ho hzero
  refine ⟨a, ha, ?_⟩
  rintro ⟨t,h,x⟩ ⟨ht, ⟨h₁,h₂⟩, hx⟩
  have hz : (t, (0 : ℝ), x) ∈ slabBox τ 0 := ⟨ht, ⟨le_rfl, le_rfl⟩, hx⟩
  apply hthick
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hz
  rw [dist_eq_norm, sample_dist, sub_zero, abs_of_nonneg h₁, sub_self, norm_zero]
  exact max_le h₂ ha.le

#print axioms continuum_tube
end EMKG.Full
