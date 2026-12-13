import NearFlatLimit

/-! A common observed speed bound for the unfiltered spatial equation on
compatible trial states. Its constant is chosen before the sampling grid
and Fourier cutoff. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
open Full.PositiveStep Set
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem direct_speed (b : Module.Basis α ℝ State) (κ e μ : ℝ) (s : ℕ)
    {D₀ : Sets α} {C : ℝ} (d : Domain D₀ b (s+2) C) (hs : 4 ≤ s) (hκ : κ ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n m : ℕ, ∀ w ∈ derivativeSpace b m, w ∈ D₀ m → ∀ i,
      ‖Full.J (moves n) (spacing n) i (sliceSampler n
        (GravityEquation.canonical ∘ spatialRhs κ e μ (poly b (s+2) w)))‖ ≤ L := by
  obtain ⟨A,hA,stages⟩ := stage_cap b κ e μ d hs
  refine ⟨sampleScale b*A,mul_nonneg (zero_le_one.trans (le_max_left _ _)) hA,?_⟩
  intro n m w hw hd i
  let u := spatialRhs κ e μ (poly b (s+2) w)
  have cap : Cap 5 (stateSpectrum b u) A := stages m w hd
  obtain ⟨_,⟨p⟩⟩ := d.build κ e μ
  have hu := poly_smooth b (s+2) w
  have sm := rhs_smooth κ e μ hκ _ hu (p.chart.pos (ix w hd)) (p.chart.lapse (ix w hd))
    (mem_input _ hw).2
  have per := rhs_wrap κ e μ _ (hu.differentiable (by simp)) (poly_periodic b _ w)
  have inv := state_inversion b u sm.continuous per cap
  have size : FourierSize 5 (GravityEquation.canonical ∘ u) ((2*‖realSample b‖)*A) := by
    refine ⟨fun d => realSample b (stateSpectrum b u d),
      fun d => realSample b (rotation α (stateSpectrum b u d)),?_,state_sample_series b u inv⟩
    intro Ω
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap.2 Ω) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← mul_pow,mul_left_comm (2*‖realSample b‖)]
    have hw := (wt_pos 5 d).le
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (channel_bound b _) hw) 2
  refine (sampler_estimate (show 4 ≤ 5 by decide) (by positivity) size n i).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA

#print axioms direct_speed
end EMKG.Uniform.Torus.Family
