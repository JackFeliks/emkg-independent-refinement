import SampleDefect
import ConcreteTails

/-! The double taper loses one spatial derivative in the observed
estimate. Sampling scale is independent of the two discretizations. -/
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

theorem tail_point {s : ℕ} (a : Freq → Fibre α) (hm : 0 < (m:ℝ)) (d : Freq) :
    wt s d * ‖tailSpectrum m a d‖ ≤ (m:ℝ)⁻¹ * (wt (s+1) d * ‖a d‖) := by
  have hw := (wt_pos (s+1) d).le
  rcases le_total ‖d‖ (m:ℝ) with lo | hi
  · rw [tailSpectrum,taper_low hm d lo,one_pow,one_smul,sub_self,norm_zero,mul_zero]
    positivity
  have hχ : (taper m d)^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (taper_range m d).1 (taper_range m d).2 2
  have h : ‖tailSpectrum m a d‖ ≤ ‖a d‖ := by
    have eq : tailSpectrum m a d = ((taper m d)^2 - 1) • a d := by
      rw [sub_smul,one_smul,tailSpectrum]
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hχ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [sq_nonneg (taper m d)])
  refine (mul_le_mul_of_nonneg_left h (wt_pos s d).le).trans ?_
  rw [le_inv_mul_iff₀ hm,show wt (s+1) d = (1+‖d‖)*wt s d by simp [wt,pow_succ'],mul_assoc]
  exact mul_le_mul_of_nonneg_right (hi.trans (le_add_of_nonneg_left zero_le_one))
    (mul_nonneg (wt_pos s d).le (norm_nonneg _))

theorem tail_cap {s : ℕ} {a : Freq → Fibre α} {A : ℝ} (hm : 0 < (m:ℝ))
    (h : Cap (s+1) a A) : Cap s (tailSpectrum m a) ((m:ℝ)⁻¹ * A) := by
  refine ⟨mul_nonneg (by positivity) h.1,fun Ω => ?_⟩
  unfold Budget
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 Ω) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (wt_pos s d).le (norm_nonneg _)) (tail_point a hm d) 2

theorem observed_tail_bound (b : Module.Basis α ℝ State) (n m : ℕ) (u : Spatial → State)
    {A : ℝ} (hm : 0 < (m:ℝ)) (h : Cap 5 (stateSpectrum b u) A)
    (inv : ∀ i x, HasSum (fun d => phase x d * stateSpectrum b u d i)
      (↑(b.coord i (u x)))) (i : Grid n) :
    observedTail b n m u i ≤ (sampleScale b * A)*(m:ℝ)⁻¹ := by
  have cap := tail_cap (s:=4) hm h
  let a := tailSpectrum m (stateSpectrum b u)
  have size : FourierSize 4 ((canonical ∘ doubleFilter b m u) - (canonical ∘ u))
      ((2*‖realSample b‖)*((m:ℝ)⁻¹*A)) := by
    refine ⟨fun d => realSample b (a d),fun d => realSample b (rotation α (a d)),?_,
      defect_series b u hm inv⟩
    intro Ω
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap.2 Ω) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← mul_pow,mul_left_comm (2*‖realSample b‖)]
    have hw := (wt_pos 4 d).le
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (channel_bound b (a d)) hw) 2
  have ha := h.1
  rw [observedTail,← map_sub]
  refine (sampler_estimate (le_refl 4) (by positivity) size n i).trans ?_
  rw [mul_comm (m:ℝ)⁻¹ A,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    mul_assoc (2*samplingScale) 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
    (by positivity)

#print axioms tail_point
#print axioms tail_cap
#print axioms observed_tail_bound
end EMKG.Uniform.Torus.Family
