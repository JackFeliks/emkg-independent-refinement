import SampleSeries

/-! A uniform operator bound for the actual polynomial-to-grid sampler.
No relation between the two spatial resolutions is imposed. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
open Full.PositiveStep Set
open GravityEquation (canonical)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α] {m : ℕ}

theorem channel_bound (b : Module.Basis α ℝ State) (z : Fibre α) :
    ‖realSample b z‖ + ‖realSample b (rotation α z)‖ ≤ (2*‖realSample b‖)*‖z‖ := by
  rw [two_mul,add_mul]
  exact add_le_add ((realSample b).le_opNorm z) (((realSample b).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (rotation_cap z) (norm_nonneg _)))

theorem poly_fourier_size (b : Module.Basis α ℝ State) (s : ℕ) (w : SpaceN α m) :
    FourierSize s (canonical ∘ poly b s w) ((2*‖realSample b‖)*‖w‖) := by
  refine ⟨fun d => realSample b (profile s w d),
    fun d => realSample b (rotation α (profile s w d)),?_,sample_series b s w⟩
  intro Ω
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((profile_bound s w).2 Ω) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_pow,mul_left_comm (2*‖realSample b‖)]
  have hw : 0 ≤ wt s d := by unfold wt; positivity
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (channel_bound b _) hw) 2

def sampleScale (b : Module.Basis α ℝ State) := max 1 (2 * samplingScale * (2 * ‖realSample b‖))

theorem sample_bound (b : Module.Basis α ℝ State) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ s : ℕ, 4 ≤ s → ∀ (m n : ℕ) (i : Grid n) (w : SpaceN α m),
      ‖Full.J (moves n) (spacing n) i (samplePoly b (s+2) n w)‖ ≤ H*‖w‖ := by
  refine ⟨sampleScale b,le_max_left _ _,?_⟩
  intro s hs m n i w
  rw [samplePoly_eq]
  refine (sampler_estimate (show 4 ≤ s+2 by omega) (by positivity)
    (poly_fourier_size b (s+2) w) n i).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

#print axioms channel_bound
#print axioms poly_fourier_size
#print axioms sample_bound
end EMKG.Uniform.Torus.Family
