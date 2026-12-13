import LatticeWeight

/-! Pointwise Sobolev multiplier estimates on the actual three-dimensional
integer lattice. The constant depends only on the derivative count. -/

noncomputable section
namespace EMKG.Uniform

private theorem max_weight (s : ℕ) (x y : Freq) :
    wt s x ≤ ((s:ℝ)+1)*2^s * ((1+‖y‖)^s + (1+‖x-y‖)^s) := by
  let d := 1 + ‖x-y‖
  let b := 1 + ‖y‖
  have hd : 0 ≤ d := by unfold d; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have tri : 1 + ‖x‖ ≤ 2 * max d b := by
    have le : 1 + ‖x‖ ≤ d + b := by
      unfold d b
      linarith only [norm_sub_norm_le x y]
    exact le.trans ((add_le_add (le_max_left d b) (le_max_right d b)).trans_eq
      (two_mul _).symm)
  have bd : max d b ^ s ≤ b ^ s + d ^ s := by
    rcases le_total d b with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_right (pow_nonneg hd _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_left (pow_nonneg hb _)
  have a : (2:ℝ)^s ≤ ((s:ℝ)+1)*2^s :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
  refine (pow_le_pow_left₀ (by positivity) tri s).trans ?_
  rw [mul_pow]
  exact mul_le_mul a bd (by positivity) (by positivity)

theorem prod_weight (s : ℕ) (x y : Freq) :
    wt s x ≤ ((s:ℝ)+1)*2^s * ((1+‖x-y‖)*wt s y + wt s (x-y)*(1+‖y‖)) := by
  refine (max_weight s x y).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

theorem loss_weight (s : ℕ) (x y : Freq) :
    wt s x * ‖y‖ ≤ ((s:ℝ)+1)*2^s * ((1+‖x-y‖)*wt (s+1) y + wt s (x-y)*(1+‖y‖)) := by
  have p := mul_le_mul (max_weight s x y) (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) :
    ‖y‖ ≤ 1+‖y‖) (norm_nonneg _) (by positivity)
  rw [mul_assoc (((s:ℝ)+1)*2^s),add_mul _ _ (1+‖y‖),← pow_succ] at p
  refine p.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

private theorem diff_step {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (s : ℕ) :
    d * max d b ^ s * b ≤ d * b ^ (s+1) + d ^ (s+1) * b := by
  rcases le_total d b with h|h
  · rw [max_eq_right h,mul_assoc,← pow_succ]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_left h,← pow_succ']
    exact le_add_of_nonneg_left (by positivity)

/-- The differentiated factor can be paid by the input at high frequency,
or by the first moment of the input when the coefficient has high frequency. -/
theorem diff_weight (s : ℕ) (x y : Freq) :
    |wt s x - wt s y| * ‖y‖ ≤ ((s:ℝ)+1)*2^s *
      ((1+‖x-y‖)*wt s y + wt s (x-y)*(1+‖y‖)) := by
  cases s with
  | zero => simp [wt]; positivity
  | succ s =>
    let d := 1 + ‖x-y‖
    let b := 1 + ‖y‖
    let a := 1 + ‖x‖
    have hd : 0 ≤ d := by unfold d; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    have ha : 0 ≤ a := by unfold a; positivity
    have diff : |a - b| ≤ d := by
      unfold a b d
      rw [add_sub_add_left_eq_sub]
      exact (abs_norm_sub_norm_le x y).trans (le_add_of_nonneg_left zero_le_one)
    have hmax : max a b ≤ 2 * max d b := by
      have le : a ≤ d + b := by
        unfold a d b
        linarith only [norm_sub_norm_le x y]
      exact (max_le le (le_add_of_nonneg_left hd)).trans
        ((add_le_add (le_max_left d b) (le_max_right d b)).trans_eq (two_mul _).symm)
    have diffpow := abs_pow_sub_pow_le a b (s+1)
    rw [Nat.add_sub_cancel,abs_of_nonneg ha,abs_of_nonneg hb] at diffpow
    have m : (2:ℝ)^s ≤ 2^(s+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have t : ((s+1:ℕ):ℝ)*2^s ≤ (((s+1:ℕ):ℝ)+1)*2^(s+1) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) m (by positivity) (by positivity)
    calc
      _ ≤ |a-b| * ((s+1:ℕ):ℝ) * max a b ^ s * ‖y‖ :=
        mul_le_mul_of_nonneg_right diffpow (norm_nonneg _)
      _ ≤ d * ((s+1:ℕ):ℝ) * (2 * max d b)^s * b := by
        have hy : ‖y‖ ≤ b := le_add_of_nonneg_left zero_le_one
        gcongr
      _ = ((s+1:ℕ):ℝ) * 2^s * (d * max d b ^ s * b) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul t (diff_step hb hd s) (by positivity) (by positivity)

#print axioms prod_weight
#print axioms loss_weight
#print axioms diff_weight
end EMKG.Uniform
