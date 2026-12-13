import TimeCapAverage
import SampleTail

/-! The exact averaged trial differs from the physical midpoint by the
sum of the temporal averaging error and the actual double-taper tail.
Both are controlled with an extra spatial derivative. -/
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

theorem projected_gap (b : Module.Basis α ℝ State) (s : ℕ) (T : ℝ)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ, 0 < (n:ℝ) → ∀ t k : ℝ, 0 ≤ t → 0 < k → t+k ≤ T →
      Cap (s+1) (profile s (avg (projectedPath b s n f t) (projectedPath b s n f (t+k))) -
        stateSpectrum b (fun x => state f (t+k/2,x))) (L*((n:ℝ)⁻¹ + k^2)) := by
  obtain ⟨A,hA,h⟩ := projected_iterated_time_bound b (s+1) 2 T (state f)
    (state_regular f hf) (state_periodic f hf pf)
  obtain ⟨B,hB,g⟩ := slab_state_cap b (s+2) T (state f) (state_regular f hf) (state_periodic f hf pf)
  refine ⟨A+B,add_nonneg hA hB,fun n hn t k ht hk hT => ?_⟩
  let y := projectedPath b (s+1) n f
  let v := stateSpectrum b (fun x => state f (t+k/2,x))
  have hs : ContDiff ℝ ∞ y := projectReal_path_smooth b n _ _ (state_regular f hf)
  have hc : ContDiff ℝ 2 y := hs.of_le (by norm_cast)
  have hl : t+k/2-k/2 = t := by ring
  have hr : t+k/2+k/2 = t+k := by ring
  have hm := mean_of_second (t:=t+k/2) (w:=y) hk hA (by
    rw [hl,hr]
    exact fun r hr' => ⟨hc.contDiffAt,h n r ⟨ht.trans hr'.1,hr'.2.trans hT⟩⟩)
  rw [hl,hr] at hm
  have a : Cap (s+1) (profile (s+1) (avg (y t) (y (t+k))) - profile (s+1) (y (t+k/2)))
      (A*(k/2)^2) := by
    rw [← profile_sub]
    exact (profile_bound _ _).mono hm
  have e : profile (s+1) (y (t+k/2)) - v = tailSpectrum n v := by
    funext d
    rw [Pi.sub_apply,tailSpectrum]
    exact congrArg (fun z => z - v d) (input_spectrum b (s+1) _ hn d)
  have c := tail_cap (s:=s+1) hn (g (t+k/2) ⟨by linarith,by linarith⟩)
  have d : Cap (s+1) (profile (s+1) (y (t+k/2)) - v) ((n:ℝ)⁻¹*B) := by
    rw [e]
    exact c
  have j := a.add d
  rw [sub_add_sub_cancel] at j
  have eq : avg (projectedPath b s n f t) (projectedPath b s n f (t+k)) =
      weaken α n (avg (y t) (y (t+k))) := by
    simp only [avg,y,map_smul,map_add,projectedPath_weaken]
  rw [eq,profile_weaken]
  apply j.mono
  have p := mul_nonneg hA (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  have q := mul_nonneg hB (sq_nonneg k)
  nlinarith only [p,q,mul_nonneg hA (sq_nonneg k)]

#print axioms projected_gap
end EMKG.Uniform.Torus.Family
