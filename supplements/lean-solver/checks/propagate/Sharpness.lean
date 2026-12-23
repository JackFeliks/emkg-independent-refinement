import proofs.TubeBridge

open Metric EMKG.Propagate

/-! Scalar counterexamples with a = c = x = E = 0 and k = R = 1. -/
namespace EMKG.Propagate.Controls

/-- At q = 1 the full budget holds, yet both 0 and 1 solve the equation. -/
theorem threshold :
    ∃ f : ℝ → ℝ,
      ‖(0:ℝ) - 0 - (1:ℝ) • f (mid 0 0)‖ ≤ 0 ∧
      LipschitzOnWith 2 f (closedBall (mid 0 0) ((0+1)/2)) ∧
      (1:ℝ)*2/2 = 1 ∧ (0:ℝ)+0+1*2/2*(0+1) ≤ 1 ∧
      ¬ ∃! y, y ∈ closedBall (0:ℝ) 1 ∧ y = 0 + (1:ℝ) • f (mid 0 y) := by
  refine ⟨fun z => 2*z, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [mid]
  · apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x _ y _
    rw [← mul_sub, norm_mul]
    norm_num
  · rintro ⟨y, _, unique⟩
    have h₀ := unique 0 (by norm_num [mem_closedBall, mid])
    have h₁ := unique 1 (by norm_num [mem_closedBall, dist_eq_norm, mid])
    exact zero_ne_one (h₀.trans h₁.symm)

/-- Omitting the q(E+R) term allows q = 1/2 and r = 1, but the root is 2. -/
theorem budget :
    ∃ f : ℝ → ℝ,
      ‖(0:ℝ) - 0 - (1:ℝ) • f (mid 0 0)‖ ≤ 1 ∧
      LipschitzOnWith 1 f (closedBall (mid 0 0) ((0+1)/2)) ∧
      (1:ℝ)*1/2 < 1 ∧ (1:ℝ)+0 ≤ 1 ∧
      ¬ ∃ y, y ∈ closedBall (0:ℝ) 1 ∧ y = 0 + (1:ℝ) • f (mid 0 y) := by
  refine ⟨fun z => z+1, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [mid]
  · apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x _ y _
    rw [add_sub_add_right_eq_sub]
    norm_num
  · rintro ⟨y, hy, eq⟩
    rw [mem_closedBall, dist_eq_norm, sub_zero, Real.norm_eq_abs] at hy
    simp only [mid, zero_add, smul_eq_mul] at eq
    linarith only [eq, (le_abs_self y).trans hy]

end EMKG.Propagate.Controls

#print axioms EMKG.Propagate.step
#print axioms EMKG.Propagate.chain
#print axioms EMKG.Propagate.Controls.threshold
#print axioms EMKG.Propagate.Controls.budget

namespace EMKG.Weighted.Controls

/-- A one-coordinate equality case b+t=R. The analytic variation bound
holds, yet there are two distinct roots for the very same nominal input. -/
theorem boundary :
    ∃ f : (Unit → ℝ) → (Unit → ℝ),
      Variation f 0 0 0 1 1 1 ∧ f 0 = 0 ∧
      ∃ y z : Unit → ℝ, y ∈ box 0 1 ∧ z ∈ box 0 1 ∧ y ≠ z ∧
        y = 0 + (1:ℝ) • f (mid 0 y) ∧ z = 0 + (1:ℝ) • f (mid 0 z) := by
  refine ⟨fun p i => 2 * p i, ?_, by ext; simp, 0, 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _ v _ δ _ h i
    have d := h i
    simp only [Pi.zero_apply, Pi.one_apply, zero_add, mul_one] at d
    rw [one_mul, one_mul, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), Pi.one_apply, mul_one]
    exact d
  · intro i
    norm_num
  · intro i
    norm_num
  · exact zero_ne_one
  · ext
    norm_num [mid]
  · ext
    norm_num [mid]

end EMKG.Weighted.Controls

#print axioms EMKG.Weighted.variation_of_directional
#print axioms EMKG.Weighted.image_bound
#print axioms EMKG.Weighted.step
#print axioms EMKG.Weighted.chain
#print axioms EMKG.Weighted.Controls.boundary

#print axioms EMKG.Enclose.Tube.passed
#print axioms EMKG.Enclose.Tube.real_bounds
#print axioms EMKG.Enclose.Tube.certificate
