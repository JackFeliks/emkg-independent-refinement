import FastSpeedGrad

/-! Compact control of spatial differences of each oriented Hamiltonian gradient. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576


theorem gradient_increments (U : Region) (κ e μ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ)
      (x : Phase I), Inside T h U x → ∀ σ i j,
      ‖siteGrad T h κ e μ σ x i - siteGrad T h κ e μ σ x j‖ ≤
      L * ‖J T h i x - J T h j x‖ := by
  let f : ℝ × OJet → OJet := fun z => oGrad κ e μ z.1 z.2
  have smooth (σ : Bool) : ContDiffOn ℝ 1 (f ∘ orientJet σ) U.S := by
    intro j hj
    have hc : ContDiff ℝ 1 (orientJet σ) := by
      cases σ <;> unfold orientJet <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    have eq : (orientJet σ j).2.1.1 = j.2.1.1 := by cases σ <;> rfl
    have good := U.hs j hj
    have hg := oGrad_smooth κ e μ (orientJet σ j) (by rw [eq]; exact good.1)
      (by rw [eq]; exact good.2)
    exact ((hg.of_le (m := 1) (by simp)).comp j hc.contDiffAt).contDiffWithinAt
  obtain ⟨A,hA⟩ := (smooth true).exists_lipschitzOnWith one_ne_zero U.hv U.hc
  obtain ⟨B,hB⟩ := (smooth false).exists_lipschitzOnWith one_ne_zero U.hv U.hc
  refine ⟨max (A : ℝ) B,A.coe_nonneg.trans (le_max_left _ _),?_⟩
  intro I _ T h x hx σ i j
  have eq : slots (base h) (J T h) x i - slots (base h) (J T h) x j =
      J T h i x - J T h j x := add_sub_add_left_eq_sub _ _ _
  change ‖f (step h σ,oObs T h σ i x) - f (step h σ,oObs T h σ j x)‖ ≤ _
  rw [← orientJet_obs, ← orientJet_obs, ← eq]
  cases σ
  · exact (hB.norm_sub_le (hx i) (hx j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (hA.norm_sub_le (hx i) (hx j)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

#print axioms gradient_increments
end EMKG.Full.Selector
