import FourShell
import FourPhase
noncomputable section
namespace EMKG.Full.Length
open EMKG.Uniform EMKG.Uniform.Torus Series PositiveStep CoupledSymbol
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

open Projection Family

variable {α : Type} [Fintype α] {m : ℕ}

private def coordWave (p : ℕ) (z : SpaceN α m) (i : α) (x : Spatial) : ℂ :=
  ∑ k, phase x (mode m k) * filtered p z k i

private theorem coord_smooth (p : ℕ) (z : SpaceN α m) (i : α) :
    ContDiff ℝ ∞ (coordWave p z i) :=
  ContDiff.sum fun k _ => wave_smooth (mode m k) (filtered p z k i)

private theorem coord_bound (s : ℕ) (hs : 4 ≤ s) (j : ℕ) (hj : j ≤ 4) (z : SpaceN α m)
    {B : ℝ} (hb : 0 ≤ B) (h : ‖z‖ ≤ B) (i : α) (x : Spatial) :
    ‖iteratedFDeriv ℝ j (coordWave (s+2) z i) x‖ ≤
      3^j * (Real.sqrt (∑' d : Freq, ((1+‖d‖)⁻¹)^4) * B) := by
  let f (k : Band m) (y : Spatial) := phase y (mode m k) * filtered (s+2) z k i
  have sm (k : Band m) (_ : k ∈ Finset.univ) : ContDiffAt ℝ j (f k) x :=
    (contDiff_infty.mp (wave_smooth _ _) j).contDiffAt
  have budget := ((profile_bound (s+2) z).mono h).2 (Finset.univ.image (mode m))
  unfold Budget at budget
  rw [Finset.sum_image (mode_inj m).injOn] at budget
  simp only [profile_mode] at budget
  have fourth := fourth_budget s hs j hj m (fun k => ‖filtered (s+2) z k‖) hb budget
  rw [show coordWave (s+2) z i = fun y => ∑ k, f k y from rfl,iteratedFDeriv_fun_sum_apply sm]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left fourth (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (wave_bound _ _ j x).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (filtered (s+2) z k) i) (by positivity))
    (by positivity)

/-- Uniform spatial bounds through the fourth derivative of the actual
filtered 69-component polynomial, for every cutoff (including zero). -/
theorem poly_uc (b : Module.Basis α ℝ State) (s : ℕ) (hs : 4 ≤ s)
    {ι : Type} (m : ι → ℕ) (w : ∀ a, SpaceN α (m a))
    (B : ℝ) (hb : 0 ≤ B) (h : ∀ a, ‖w a‖ ≤ B) :
    UC 4 (fun a => poly b (s+2) (w a)) := by
  let L (i : α) := (ContinuousLinearMap.toSpanSingleton ℝ (b i)).comp Complex.reCLM
  refine ⟨fun a => poly_smooth _ _ _,?_⟩
  intro K _ j hj
  let C := 3^j * (Real.sqrt (∑' d : Freq, ((1+‖d‖)⁻¹)^4) * B)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨∑ i, ‖L i‖ * C, Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hc, ?_⟩
  intro a x _
  let f (i : α) := L i ∘ coordWave (s+2) (w a) i
  have sm (i : α) (_ : i ∈ Finset.univ) : ContDiffAt ℝ j (f i) x :=
    ((L i).contDiff.comp (contDiff_infty.mp (coord_smooth (s+2) (w a) i) j)).contDiffAt
  have eq : poly b (s+2) (w a) = fun y => ∑ i, f i y := funext (poly_sum b (s+2) (w a))
  rw [eq,iteratedFDeriv_fun_sum_apply sm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ((L i).norm_iteratedFDeriv_comp_left
    (contDiff_infty.mp (coord_smooth (s+2) (w a) i) j).contDiffAt le_rfl).trans
    (mul_le_mul_of_nonneg_left (coord_bound s hs j hj (w a) hb (h a) i x) (norm_nonneg _))

#print axioms poly_uc
end EMKG.Full.Length
