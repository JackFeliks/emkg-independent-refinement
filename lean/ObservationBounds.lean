import SampleTail
import PhysicalInversion
import StageCap

/-! Simultaneous estimates on the actual observations of the node state
and the stage Hamiltonian velocity. Both constants are fixed before the
grid and cutoff are chosen. No reconstruction or uniform spectral
assumptions on the velocity are needed beyond the trial domain. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
open Full.PositiveStep Set
open GravityEquation (state state_regular state_periodic)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem observation_bounds (b : Module.Basis α ℝ State) (κ e μ T : ℝ) (s : ℕ)
    {D₀ : Sets α} {C : ℝ} (d : Domain D₀ b (s+2) C) (hs : 4 ≤ s) (hκ : κ ≠ 0)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ H Q : ℝ, 1 ≤ H ∧ 0 ≤ Q ∧
      (∀ (m n : ℕ) (i : Grid n) (w : SpaceN α m),
        ‖Full.J (moves n) (spacing n) i (samplePoly b (s+2) n w)‖ ≤ H*‖w‖) ∧
      (∀ n m : ℕ, 0 < (m:ℝ) → ∀ t ∈ Icc 0 T, ∀ i,
        observedTail b n m (fun x => state f (t,x)) i ≤ H*(m:ℝ)⁻¹) ∧
      (∀ n m : ℕ, 0 < (m:ℝ) → ∀ w ∈ derivativeSpace b m, w ∈ D₀ m → ∀ i,
        observedTail b n m (spatialRhs κ e μ (poly b (s+2) w)) i ≤ Q*(m:ℝ)⁻¹) := by
  obtain ⟨L,hL,obs⟩ := sample_bound b
  obtain ⟨A,_,nodes⟩ := slab_state_cap b 5 T (state f) (state_regular f hf) (state_periodic f hf pf)
  obtain ⟨B,hB,stages⟩ := stage_cap b κ e μ d hs
  have sc : 0 ≤ sampleScale b := zero_le_one.trans (le_max_left _ _)
  refine ⟨max L (sampleScale b*A),sampleScale b*B,hL.trans (le_max_left _ _),
    mul_nonneg sc hB,?_,?_,?_⟩
  · intro m n i w
    exact (obs s hs m n i w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro n m hm t ht i
    have cap := nodes t ht
    have inv := state_inversion b _ (slice_smooth f hf t).continuous (slice_wrap f hf pf t) cap
    exact (observed_tail_bound b n m _ hm cap inv i).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro n m hm w hw hd i
    obtain ⟨_,⟨p⟩⟩ := d.build κ e μ
    have cap := stages m w hd
    have hu := poly_smooth b (s+2) w
    have sm := rhs_smooth κ e μ hκ _ hu (p.chart.pos (ix w hd)) (p.chart.lapse (ix w hd))
      (mem_input _ hw).2
    have per := rhs_wrap κ e μ _ (hu.differentiable (by simp)) (poly_periodic b _ w)
    exact observed_tail_bound b n m _ hm cap (state_inversion b _ sm.continuous per cap) i

#print axioms observation_bounds
end EMKG.Uniform.Torus.Family
