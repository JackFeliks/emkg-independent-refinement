import TimeCapPath

/-! The projected reference midpoint automatically has one extra spatial
derivative uniformly in the discretization. Both endpoints are bounded
in the stronger weighted coordinates before averaging. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Full.GravityEquation
  Full.PositiveStep Physical
open TimeRef
open Series
open scoped ContDiff Real
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem projectedPath_weaken (b : Module.Basis α ℝ State) (s n : ℕ) (f : Fields) (t : ℝ) :
    weaken α n (projectedPath b (s+1) n f t) = projectedPath b s n f t := by
  refine PiLp.ext fun k => ?_
  let d := mode n k
  let v := stateSpectrum b (fun x => state f (t,x)) d
  have he (r : ℕ) : projectedPath b r n f t k = (taper n d * wt r d) • v := by
    refine PiLp.ext fun i => ?_
    simp only [projectedPath,projectReal,stateSpectrum,v,d,PiLp.toLp_apply,PiLp.smul_apply,
      Complex.real_smul]
  change (1+‖d‖)⁻¹ • (projectedPath b (s+1) n f t k) = _
  rw [he,he,wt,wt,pow_succ,← mul_assoc,mul_comm _ (1+‖d‖),mul_smul,
    inv_smul_smul₀ (by positivity)]

theorem projectedPath_average_bound (b : Module.Basis α ℝ State) (s : ℕ) (T : ℝ)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc 0 T,
      Size (s+1) (mode n) (fun l => ‖filtered s
        (avg (projectedPath b s n f t) (projectedPath b s n f r)) l‖) H := by
  obtain ⟨A,_,h⟩ := slab_state_cap b (s+1) T (state f) (state_regular f hf) (state_periodic f hf pf)
  refine ⟨max 1 A,le_max_left _ _,fun n t ht r hr => ?_⟩
  let y := projectedPath b (s+1) n f
  have bound (z : ℝ) (hz : z ∈ Set.Icc 0 T) : ‖y z‖ ≤ A :=
    tapered_project_bound b (s+1) n _ (h z hz)
  have he : avg (projectedPath b s n f t) (projectedPath b s n f r) =
      weaken α n (avg (y t) (y r)) := by
    simp only [avg,y,map_smul,map_add,projectedPath_weaken]
  rw [he,filtered_weaken]
  apply filtered_size
  refine le_trans ?_ (le_max_right _ _)
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith [norm_add_le (y t) (y r),bound t ht,bound r hr]

#print axioms projectedPath_weaken
#print axioms projectedPath_average_bound
end EMKG.Uniform.Torus.Family
