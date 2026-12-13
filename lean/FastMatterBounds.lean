import FastMatter

/-! Compact bounds for the mixed third derivatives in the split estimate.
Bound the derivative of the Hessian on one argument first. -/
noncomputable section
namespace EMKG.Full.Length
open Set Relative PositiveStep
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem derivative_action_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E → F) (K : Set E) (hc : IsCompact K)
    (hs : ∀ j ∈ K, ContDiffAt ℝ 1 H j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ K, ∀ w : E, ‖fderiv ℝ H j w‖ ≤ C * ‖w‖ := by
  have sm : ContinuousOn (fderiv ℝ H) K := by
    intro j hj
    have d : ContDiffAt ℝ 0 (fderiv ℝ H) j := (hs j hj).fderiv_right (by norm_num)
    exact d.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn sm
  refine ⟨max C 0, le_max_right _ _, fun j hj w => ?_⟩
  exact ((fderiv ℝ H j).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((hC j hj).trans (le_max_left _ _)) (norm_nonneg w))

theorem compact_third_bound (f : E → ℝ) (K : Set E) (hc : IsCompact K)
    (hs : ∀ j ∈ K, ContDiffAt ℝ 3 f j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x y z : E,
      |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) p x y z| ≤ C * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h : ∀ j ∈ K, ContDiffAt ℝ 1 (hess f) j := by
    intro j hj
    have g : ContDiffAt ℝ 2 (grad f) j := (hs j hj).fderiv_right (by norm_num)
    exact g.fderiv_right (by norm_num)
  obtain ⟨C,hC,b⟩ := derivative_action_bound _ _ hc h
  refine ⟨C,hC,fun p hp x y z => ?_⟩
  exact (double_apply_le (fderiv ℝ (hess f) p x) y z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (b p hp x) (norm_nonneg y)) (norm_nonneg z))

#print axioms compact_third_bound
end EMKG.Full.Length
