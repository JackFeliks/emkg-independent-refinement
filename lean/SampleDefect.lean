import SampleBound
import TimeCapBound
import ResidualProjected

/-! Spectral error of the actual double taper, read in the two real
channels with no projection to real coefficients ahead of synthesis. -/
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

theorem input_spectrum (b : Module.Basis α ℝ State) (s : ℕ) (u : Spatial → State)
    (hm : 0 < (m:ℝ)) (d : Freq) :
    profile s (projectReal b m (fun d => taper m d * wt s d) u) d =
      (taper m d)^2 • stateSpectrum b u d := by
  by_cases hd : d ∈ Set.range (mode m)
  · obtain ⟨k,rfl⟩ := hd
    rw [profile_mode]
    have eq : projectReal b m (fun d => taper m d * wt s d) u k =
        (taper m (mode m k) * wt s (mode m k)) • stateSpectrum b u (mode m k) := by
      refine PiLp.ext fun i => ?_
      simp only [projectReal,stateSpectrum,PiLp.toLp_apply,PiLp.smul_apply,Complex.real_smul]
    change (wt s (mode m k))⁻¹ • (taper m (mode m k) •
      (projectReal b m (fun d => taper m d * wt s d) u k)) = _
    rw [eq,← input_output_weight s m (mode m k),inputWeight,smul_smul,smul_smul,mul_assoc]
  · let z := projectReal b m (fun d => taper m d * wt s d) u
    change (wt s d)⁻¹ • (extend (mode m) (Projection.J (mode m) (taper m) z) d) = _
    rw [away _ _ hd,smul_zero,outside hm d hd,zero_pow (by decide : 2 ≠ 0),zero_smul]

theorem state_sample_series (b : Module.Basis α ℝ State) (u : Spatial → State)
    (inv : ∀ i x, HasSum (fun d => phase x d * stateSpectrum b u d i)
      (↑(b.coord i (u x)))) (x : Spatial) :
    HasSum (fun d => harmonic d (realSample b (stateSpectrum b u d))
      (realSample b (rotation α (stateSpectrum b u d))) x) (canonical (u x)) := by
  have sm : HasSum (fun d => ∑ i, (phase x d * stateSpectrum b u d i).re • canonical (b i))
      (∑ i, b.coord i (u x) • canonical (b i)) :=
    hasSum_sum fun i _ => (Complex.reCLM.hasSum (inv i x)).smul_const _
  have eq := congrArg canonicalProjection (b.sum_repr (u x))
  rw [map_sum] at eq
  simp only [map_smul] at eq
  simp_rw [harmonic_sample]
  have eq' : (∑ i, b.coord i (u x) • canonical (b i)) = canonical (u x) := eq
  rw [← eq']
  exact sm

def tailSpectrum (m : ℕ) (a : Freq → Fibre α) (d : Freq) :=
  (taper m d)^2 • a d - a d

theorem defect_series (b : Module.Basis α ℝ State) (u : Spatial → State)
    (hm : 0 < (m:ℝ)) (inv : ∀ i x, HasSum (fun d => phase x d * stateSpectrum b u d i)
      (↑(b.coord i (u x)))) (x : Spatial) :
    HasSum (fun d => harmonic d (realSample b (tailSpectrum m (stateSpectrum b u) d))
      (realSample b (rotation α (tailSpectrum m (stateSpectrum b u) d))) x)
      (canonical (doubleFilter b m u x) - canonical (u x)) := by
  have ht := sample_series b 4 (projectReal b m (fun d => taper m d * wt 4 d) u) x
  simp only [input_spectrum b 4 u hm,projected_poly] at ht
  apply (ht.sub (state_sample_series b u inv x)).congr_fun
  intro d
  simp only [tailSpectrum,PositiveStep.harmonic,map_sub,smul_sub]
  abel

#print axioms input_spectrum
#print axioms state_sample_series
#print axioms defect_series
end EMKG.Uniform.Torus.Family
