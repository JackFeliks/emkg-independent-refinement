import FourierBound

/-! A one-derivative tail estimate for finite or infinite Fourier series.
The mass already includes the weights of the lower Sobolev norm. -/
noncomputable section
namespace EMKG.TimeRef

def Tail (m : ℕ) (b d : ℝ) : Prop :=
  ∃ (ι : Type) (q χ mass : ι → ℝ),
    (∀ i, 0 ≤ mass i) ∧ (∀ i, χ i ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ i, q i ≤ (m:ℝ) → χ i = 1) ∧
    Summable (fun i => q i ^ 2 * mass i) ∧
    (∑' i, q i ^ 2 * mass i) ≤ b^2 ∧
    d^2 ≤ ∑' i, (1 - χ i)^2 * mass i

theorem Tail.bound {b d : ℝ} {m : ℕ} (hm : 0 < (m:ℝ)) (hb : 0 ≤ b)
    (tail : Tail m b d) : d ≤ b*(m:ℝ)⁻¹ := by
  obtain ⟨ι,q,χ,f,hf,hχ,lo,sm,total,loss⟩ := tail
  have pos (i : ι) : 0 ≤ (1-χ i)^2*f i := mul_nonneg (sq_nonneg _) (hf i)
  have bd (i : ι) : (1-χ i)^2*f i ≤ ((m:ℝ)⁻¹)^2 * (q i^2*f i) := by
    rw [← mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (hf i)
    rcases le_or_gt (q i) (m:ℝ) with h|h
    · simp only [lo i h, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    apply pow_le_pow_left₀ (sub_nonneg.mpr (hχ i).2) _ 2
    exact (sub_le_self _ (hχ i).1).trans ((one_le_inv_mul₀ hm).mpr h.le)
  have sm' := sm.mul_left ((m:ℝ)⁻¹^2)
  have sm₀ := Summable.of_nonneg_of_le pos bd sm'
  apply le_of_sq_le_sq _ (by positivity)
  have h := loss.trans (sm₀.tsum_le_tsum bd sm')
  rw [tsum_mul_left] at h
  rw [mul_pow,mul_comm (b^2)]
  exact h.trans (mul_le_mul_of_nonneg_left total (sq_nonneg _))

#print axioms Tail.bound
end EMKG.TimeRef
