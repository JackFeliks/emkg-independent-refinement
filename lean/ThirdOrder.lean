import Chord

/-! A directional third derivative bound controls the variation of the
contracted Hessian along the same chord. No operator norm bound is used. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem third_controls {a b : V × V} {g : V × V → ℝ} {M : ℝ}
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 3 g (chord a b t))
    (third : ∀ t ∈ Icc (0:ℝ) 1,
      |fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (chord a b t) (b-a) (b-a) (b-a)| ≤ M) :
    ∀ t ∈ Icc (0:ℝ) 1,
      |(fderiv ℝ (fderiv ℝ g) (chord a b t) - fderiv ℝ (fderiv ℝ g) a) (b-a) (b-a)| ≤ M := by
  let H := fderiv ℝ (fderiv ℝ g)
  let F (t : ℝ) := H (chord a b t) (b-a) (b-a)
  let D (t : ℝ) := fderiv ℝ H (chord a b t) (b-a) (b-a) (b-a)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hc : HasDerivAt (chord a b) (b-a) t := by
      have h := ((hasDerivAt_id' t).smul_const (b-a)).const_add a
      rw [one_smul] at h
      exact h
    have h₁ : ContDiffAt ℝ 2 (fderiv ℝ g) (chord a b t) :=
      (hg t ht).fderiv_right (by norm_num)
    have h₂ : ContDiffAt ℝ 1 H (chord a b t) := h₁.fderiv_right (by norm_num)
    have h := (h₂.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hc
    have c := hasDerivAt_const t (b-a)
    simpa only [map_zero, add_zero, zero_add] using! (h.clm_apply c).clm_apply c
  have bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖D s‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact third s hs
  intro t ht
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) bound (left_mem_Icc.mpr zero_le_one) ht
  have nn := (norm_nonneg _).trans (bound t ht)
  rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ht.1] at h
  have e : chord a b 0 = a := by simp [chord]
  simpa only [F, H, e, sub_apply] using
    h.trans (mul_le_of_le_one_right nn ht.2)

#print axioms third_controls
end EMKG.Full.PositiveStep
