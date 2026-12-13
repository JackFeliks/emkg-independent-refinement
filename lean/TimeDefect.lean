import Mathlib

/-! Temporal consistency for strong-norm trajectories. A symmetric interval
removes the affine part of the velocity, including its nonzero slope. -/
noncomputable section
namespace EMKG.TimeRef
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1500000

/-- Two mean value bounds on the interval with endpoints t and s. -/
theorem first_order_remainder {v : ℝ → E} {t s l r A : ℝ} (hA : 0 ≤ A)
    (ht : t ∈ Icc l r) (hs : s ∈ Icc l r)
    (reg : ∀ u ∈ Icc l r, ContDiffAt ℝ 2 v u ∧ ‖deriv (deriv v) u‖ ≤ A) :
    ‖v s - v t - (s-t) • deriv v t‖ ≤ A*|s-t|^2 := by
  have ds (u : ℝ) (hu : u ∈ Icc l r) : DifferentiableAt ℝ (deriv v) u := by
    have h : ContDiffAt ℝ 1 (deriv v) u := (reg u hu).1.derivWithin (by norm_num)
    exact h.differentiableAt one_ne_zero
  have da (u : ℝ) (hu : u ∈ Icc l r) : ‖deriv v u - deriv v t‖ ≤ A*|u-t| := by
    have b := (convex_Icc l r).norm_image_sub_le_of_norm_deriv_le ds
      (fun x hx => (reg x hx).2) ht hu
    rwa [Real.norm_eq_abs] at b
  let R (u : ℝ) := v u - u • deriv v t
  have sub (u : ℝ) (hu : u ∈ Icc (min s t) (max s t)) : u ∈ Icc l r :=
    ⟨le_trans (le_min hs.1 ht.1) hu.1, le_trans hu.2 (max_le hs.2 ht.2)⟩
  have dR (u : ℝ) (hu : u ∈ Icc (min s t) (max s t)) :
      HasDerivWithinAt R (deriv v u - deriv v t) (Icc (min s t) (max s t)) u := by
    have h := ((reg u (sub u hu)).1.differentiableAt (by norm_num)).hasDerivAt
    simpa only [R,one_smul] using!
      (h.fun_sub ((hasDerivAt_id' u).smul_const (deriv v t))).hasDerivWithinAt
        (s := Icc (min s t) (max s t))
  have bound (u : ℝ) (hu : u ∈ Icc (min s t) (max s t)) :
      ‖deriv v u - deriv v t‖ ≤ A*|s-t| := by
    apply (da u (sub u hu)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    obtain ⟨hl,hr⟩ := hu
    rcases le_total s t with st | ts
    · rw [min_eq_left st] at hl
      rw [max_eq_right st] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonpos (sub_nonpos.mpr st)]
      linarith only [hl]
    · rw [min_eq_right ts] at hl
      rw [max_eq_left ts] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr ts)]
      linarith only [hr]
  have b := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    dR bound (show t ∈ Icc (min s t) (max s t) from ⟨min_le_right _ _,le_max_right _ _⟩)
    (show s ∈ Icc (min s t) (max s t) from ⟨min_le_left _ _,le_max_left _ _⟩)
  rw [Real.norm_eq_abs, mul_assoc, ← sq] at b
  rw [show v s - v t - (s-t) • deriv v t = R s - R t by unfold R; module]
  exact b

/-- Subtract an antiderivative of the affine velocity. The quadratic part
has equal values at the two endpoints. -/
theorem secant_quarter {y v : ℝ → E} {t k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A)
    (der : ∀ s ∈ Icc (t-k/2) (t+k/2), HasDerivAt y (v s) s)
    (reg : ∃ a : E, ∀ s ∈ Icc (t-k/2) (t+k/2), ‖v s - v t - (s-t) • a‖ ≤ A*|s-t|^2) :
    ‖k⁻¹ • (y (t+k/2) - y (t-k/2)) - v t‖ ≤ A*(k/2)^2 := by
  obtain ⟨a,ha⟩ := reg
  let f (s : ℝ) := y s - s • v t - ((s-t)^2/2) • a
  have df (s : ℝ) (hs : s ∈ Icc (t-k/2) (t+k/2)) :
      HasDerivWithinAt f (v s - v t - (s-t) • a) (Icc (t-k/2) (t+k/2)) s := by
    have quad : HasDerivAt (fun x : ℝ => (x-t)^2/2) (s-t) s := by
      convert ((((hasDerivAt_id' s).sub_const t).pow 2).div_const 2) using 1 <;> first | rfl | ring
    simpa only [f,one_smul] using!
      (((der s hs).fun_sub ((hasDerivAt_id' s).smul_const (v t))).fun_sub
        (quad.smul_const a)).hasDerivWithinAt (s := Icc (t-k/2) (t+k/2))
  have bound (s : ℝ) (hs : s ∈ Icc (t-k/2) (t+k/2)) :
      ‖v s - v t - (s-t) • a‖ ≤ A*(k/2)^2 := by
    have b : |s-t| ≤ k/2 := abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
    exact (ha s hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) b 2) hA)
  have le : t-k/2 ≤ t+k/2 := by linarith only [hk]
  have b := (convex_Icc (t-k/2) (t+k/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    df bound (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  rw [show t+k/2-(t-k/2) = k by ring,Real.norm_of_nonneg hk.le] at b
  have diff : f (t+k/2) - f (t-k/2) = y (t+k/2) - y (t-k/2) - k • v t := by
    unfold f
    module
  rw [show k⁻¹ • (y (t+k/2) - y (t-k/2)) - v t =
      k⁻¹ • (f (t+k/2) - f (t-k/2)) by rw [diff]; simp only [smul_sub,inv_smul_smul₀ hk.ne']]
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
  exact (inv_mul_le_iff₀ hk).mpr (b.trans_eq (mul_comm _ _))

theorem secant_defect {y v : ℝ → E} {t k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A)
    (der : ∀ s ∈ Icc (t-k/2) (t+k/2), HasDerivAt y (v s) s)
    (reg : ∃ a : E, ∀ s ∈ Icc (t-k/2) (t+k/2), ‖v s - v t - (s-t) • a‖ ≤ A*|s-t|^2) :
    ‖k⁻¹ • (y (t+k/2) - y (t-k/2)) - v t‖ ≤ A*k^2 :=
  (secant_quarter hk hA der reg).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (half_le_self hk.le) 2) hA)

theorem secant_of_second {y v : ℝ → E} {t k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A)
    (der : ∀ s ∈ Icc (t-k/2) (t+k/2), HasDerivAt y (v s) s)
    (reg : ∀ s ∈ Icc (t-k/2) (t+k/2), ContDiffAt ℝ 2 v s ∧ ‖deriv (deriv v) s‖ ≤ A) :
    ‖k⁻¹ • (y (t+k/2) - y (t-k/2)) - v t‖ ≤ A*(k/2)^2 := by
  have ht : t ∈ Icc (t-k/2) (t+k/2) := ⟨by linarith only [hk],by linarith only [hk]⟩
  exact secant_quarter hk hA der ⟨deriv v t, fun _ hs => first_order_remainder hA ht hs reg⟩

#print axioms first_order_remainder
#print axioms secant_quarter
#print axioms secant_defect
#print axioms secant_of_second
end EMKG.TimeRef
