import GaussSampling

/-! Fourth-order cancellation by repeated divided differences in the
signed spacing. All four quotients extend smoothly through zero. Their
values away from zero give exact identities with a bounded remainder. -/
noncomputable section
namespace EMKG.Full
open Set
open scoped ContDiff
set_option maxHeartbeats 1300000

def evenStep (R : SignedPoint → ℝ) (s : ℝ) (z : SpaceTime) : ℝ :=
  (R (s,z) + R (-s,z)) / 2

private def stepQuot (R : SignedPoint → ℝ) (p : SignedPoint) : ℝ :=
  signedQuotient R (1,0) (p.1,0,p.2)

private theorem stepQuot_smooth {R : SignedPoint → ℝ} (hr : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (stepQuot R) :=
  (signedQuotient_smooth hr (1,0)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : SignedPoint => (p.1,(0 : ℝ),p.2)))

private theorem split_step {R : SignedPoint → ℝ} (hr : ContDiff ℝ ∞ R) (s : ℝ)
    (z : SpaceTime) : R (s,z) = R (0,z) + s * stepQuot R (s,z) := by
  by_cases hs : s = 0
  · simp [hs]
  unfold stepQuot
  rw [signedQuotient_ne hr (1,0) (0,z) s hs]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, zero_add, add_zero]
  rw [mul_inv_cancel_left₀ hs]
  ring

private theorem split_even {R : SignedPoint → ℝ} (hr : ContDiff ℝ ∞ R) (s : ℝ)
    (z : SpaceTime) :
    evenStep R s z = R (0,z) + s^2 * evenStep (stepQuot (stepQuot R)) s z := by
  unfold evenStep
  rw [split_step hr s, split_step hr (-s), split_step (stepQuot_smooth hr) s,
    split_step (stepQuot_smooth hr) (-s)]
  ring

private theorem even_bound {R : SignedPoint → ℝ} (hr : ContDiff ℝ ∞ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube, |evenStep R s (0,x)| ≤ C := by
  have hc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ cube) :=
    isCompact_Icc.prod (isCompact_Icc (α := Spatial))
  have hs : Continuous (fun p : ℝ × Spatial => R (p.1,0,p.2)) :=
    hr.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro s h x hx
  have hb (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : |R (t,0,x)| ≤ |C| := by
    rw [← Real.norm_eq_abs]
    exact (hC (t,x) ⟨ht,hx⟩).trans (le_abs_self _)
  have hp := abs_le.mp (hb s ⟨by linarith [h.1], h.2⟩)
  have hm := abs_le.mp (hb (-s) ⟨by linarith [h.2], by linarith [h.1]⟩)
  unfold evenStep
  exact abs_le.mpr ⟨by linarith [hp.1,hm.1], by linarith [hp.2,hm.2]⟩

/-- Two symmetric samples at half width and full width eliminate the
quadratic term. The same constant works over the whole initial cell. -/
theorem fourth_order_cancel (R : SignedPoint → ℝ) (hr : ContDiff ℝ ∞ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc (0 : ℝ) 1, ∀ x ∈ cube,
      |(4 * evenStep R (h/2) (0,x) - evenStep R h (0,x)) / 3 - R (0,0,x)| ≤ C * h^4 := by
  let R₂ := stepQuot (stepQuot R)
  let R₄ := stepQuot (stepQuot R₂)
  have h₂ : ContDiff ℝ ∞ R₂ := stepQuot_smooth (stepQuot_smooth hr)
  have h₄ : ContDiff ℝ ∞ R₄ := stepQuot_smooth (stepQuot_smooth h₂)
  obtain ⟨C,hC,hb⟩ := even_bound h₄
  refine ⟨C,hC,?_⟩
  intro h hh x hx
  have he (s : ℝ) : evenStep R s (0,x) =
      R (0,0,x) + s^2 * (R₂ (0,0,x) + s^2 * evenStep R₄ s (0,x)) := by
    rw [split_even hr]
    exact congrArg (fun y => R (0,0,x) + s^2 * y) (split_even h₂ s (0,x))
  have ha := abs_le.mp (hb (h/2) ⟨by linarith [hh.1], by linarith [hh.2]⟩ x hx)
  have hd := abs_le.mp (hb h hh x hx)
  have hm : |(evenStep R₄ (h/2) (0,x) - 4 * evenStep R₄ h (0,x)) / 12| ≤ C :=
    abs_le.mpr ⟨by linarith [ha.1,hd.2], by linarith [ha.2,hd.1]⟩
  have hid : (4 * evenStep R (h/2) (0,x) - evenStep R h (0,x)) / 3 - R (0,0,x) =
      (evenStep R₄ (h/2) (0,x) - 4 * evenStep R₄ h (0,x)) / 12 * h^4 := by
    rw [he, he]
    ring
  rw [hid, abs_mul, abs_of_nonneg (show 0 ≤ h^4 by positivity)]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

#print axioms fourth_order_cancel
end EMKG.Full
