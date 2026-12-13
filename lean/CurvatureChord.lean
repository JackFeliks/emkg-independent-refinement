import Chord

/-! Midpoint error controlled solely by the variation of the second
directional derivative along the step. The two mean value bounds do not
require an operator norm estimate for the rest of the Hessian. -/

namespace EMKG.Full.PositiveStep
open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- First freeze the curvature at a, then subtract a linear term so the
remaining slope vanishes at the midpoint. Its norm is at most M/2. -/
theorem curvature_remainder_half {a b : V × V} {g : V × V → ℝ} {M : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 g (chord a b t))
    (osc : ∀ t ∈ Icc (0 : ℝ) 1, |(fderiv ℝ (fderiv ℝ g) (chord a b t) -
      fderiv ℝ (fderiv ℝ g) a) (b-a) (b-a)| ≤ M) :
    |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤ M / 2 := by
  let C := fderiv ℝ (fderiv ℝ g) a (b-a) (b-a)
  let q (t : ℝ) := fderiv ℝ g (chord a b t) (b-a) - t * C
  let r (t : ℝ) := (fderiv ℝ (fderiv ℝ g) (chord a b t) -
    fderiv ℝ (fderiv ℝ g) a) (b-a) (b-a)
  have hc (t : ℝ) : HasDerivAt (chord a b) (b-a) t := by
    have h := ((hasDerivAt_id' t).smul_const (b-a)).const_add a
    rw [one_smul] at h
    exact h
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt q (r t) t := by
    have h : ContDiffAt ℝ 2 (fderiv ℝ g) (chord a b t) :=
      (hg t ht).fderiv_right (by norm_num)
    have hd := ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)).clm_apply
      (hasDerivAt_const t (b-a))
    simpa only [q, r, C, sub_apply, Function.comp_apply, map_zero,
      add_zero, one_mul] using! hd.fun_sub ((hasDerivAt_id' t).mul_const C)
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖r t‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact osc t ht
  have hm : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have nn := (norm_nonneg _).trans (hr _ hm)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖q t - q (1/2)‖ ≤ M / 2 := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hq s hs).hasDerivWithinAt) hr hm ht
    have dist : ‖t - 1/2‖ ≤ (1/2 : ℝ) := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [ht.1, ht.2]
    exact (h.trans (mul_le_mul_of_nonneg_left dist nn)).trans_eq (by ring)
  let F (t : ℝ) := g (chord a b t) - t^2 / 2 * C - t * q (1/2)
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt F (q t - q (1/2)) t := by
    have hd := ((hg t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc t)
    have hp : HasDerivAt (fun s : ℝ => s^2 / 2 * C) (t * C) t := by
      have hs : t * C = ((↑(2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) * 1) / 2 * C := by ring
      rw [hs]
      exact (((hasDerivAt_id' t).fun_pow 2).div_const 2).mul_const C
    have hl := (hasDerivAt_id' t).mul_const (q (1/2))
    rw [one_mul] at hl
    exact (hd.fun_sub hp).fun_sub hl
  have est := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hF t ht).hasDerivWithinAt) hbound
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have he : F 1 - F 0 = g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a) := by
    unfold F q chord
    rw [one_smul, add_sub_cancel, zero_smul, add_zero]
    ring
  rw [he, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at est
  exact est

theorem curvature_remainder {a b : V × V} {g : V × V → ℝ} {M : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 g (chord a b t))
    (osc : ∀ t ∈ Icc (0 : ℝ) 1, |(fderiv ℝ (fderiv ℝ g) (chord a b t) -
      fderiv ℝ (fderiv ℝ g) a) (b-a) (b-a)| ≤ M) :
    |g b - g a - fderiv ℝ g (chord a b (1/2)) (b-a)| ≤ M := by
  have nn := (abs_nonneg _).trans (osc 0 (left_mem_Icc.mpr zero_le_one))
  exact (curvature_remainder_half hg osc).trans (by linarith only [nn])

#print axioms curvature_remainder_half
#print axioms curvature_remainder

end EMKG.Full.PositiveStep
