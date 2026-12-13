import DerivativeLinear
import TorusDerivative

/-! Physical differentiation commutes with the exact torus coefficient.
The derivative is moved through translations of the periodic field.
The measurable representative itself is never differentiated. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real ComplexConjugate ContDiff Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open PositiveStep

private theorem wrap_plus (x y : Spatial) : wrap (x+y) = wrap x + wrap y := by
  funext i
  simp only [wrap,Pi.add_apply,add_div,AddCircle.coe_add]

private theorem character_plus (n : Freq) (x : Point) (v : Spatial) :
    mFourier n (x+wrap v) = mFourier n x * Series.phase v n := by
  have e : argument n (unwrap x + v) = argument n (unwrap x) + argument n v := by
    simp [argument,mul_add,Finset.sum_add_distrib]
  conv => lhs; rw [← wrap_unwrap x,← wrap_plus,character]
  conv => rhs; rw [← wrap_unwrap x,character]
  simp only [Series.phase,e,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem sourceCoeff_shift (f : Spatial → ℝ)
    (per : ∀ x y, wrap x = wrap y → f x = f y) (n : Freq) (v : Spatial) :
    sourceCoeff (fun x => f (x+v)) n = Series.phase v n * sourceCoeff f n := by
  rw [sourceCoeff_integral,sourceCoeff_integral,← integral_const_mul]
  conv => rhs; rw [← integral_add_right_eq_self _ (wrap v)]
  apply integral_congr_ae
  filter_upwards with x
  have h : f (unwrap x+v) = f (unwrap (x+wrap v)) := per _ _
    (by rw [wrap_plus,wrap_unwrap,wrap_unwrap])
  have e : Series.phase v n * Series.phase v (-n) = 1 := by
    rw [← Series.phase_add,add_neg_cancel]
    simp [Series.phase,argument]
  rw [h,character_plus]
  calc
    _ = (Series.phase v n * Series.phase v (-n)) *
      (mFourier (-n) x * (f (unwrap (x+wrap v)):ℂ)) := by rw [e,one_mul]
    _ = _ := by ring

private theorem spatial_coefficient_hasDerivAt (f : Spatial → ℝ)
    (hf : ContDiff ℝ ∞ f) (n : Freq) (v : Spatial) :
    HasDerivAt (fun t : ℝ => sourceCoeff (fun x => f (x + t • v)) n)
      (sourceCoeff (fun x => fderiv ℝ f x v) n) 0 := by
  let g (x : Spatial) := fderiv ℝ f x v
  let H (t : ℝ) (x : Point) := mFourier (-n) x * (f (unwrap x+t • v):ℂ)
  let H' (t : ℝ) (x : Point) := mFourier (-n) x * (g (unwrap x+t • v):ℂ)
  have hc : Continuous g := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have ih (t : ℝ) : Integrable (H t) μ :=
    source_integrable (f:=fun x => f (x+t • v)) (hf.continuous.comp
      (continuous_id.add continuous_const)) n
  have ih' : Integrable (H' 0) μ :=
    source_integrable (f:=fun x => g (x+(0:ℝ) • v)) (hc.comp
      (continuous_id.add continuous_const)) n
  have comp : IsCompact ((Set.Icc (-1:ℝ) 1) ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous (fun p : ℝ × Spatial => g (p.2+p.1 • v)) :=
    hc.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  obtain ⟨B,hB⟩ := comp.exists_bound_of_continuousOn hcont.continuousOn
  have bd : ∀ᵐ x ∂μ, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖H' t x‖ ≤ B := by
    filter_upwards with x t ht
    dsimp only [H']
    rw [norm_mul,norm_character,one_mul,Complex.norm_real]
    exact hB (t,unwrap x) ⟨ht,unwrap_mem x⟩
  have diff : ∀ᵐ x ∂μ, ∀ t ∈ Set.Icc (-1:ℝ) 1, HasDerivAt (fun s => H s x) (H' t x) t := by
    filter_upwards with x t _
    have line : HasDerivAt (fun s : ℝ => unwrap x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (unwrap x)
    exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      line).ofReal_comp.const_mul (mFourier (-n) x))
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=H) (F':=H') (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Filter.Eventually.of_forall fun t => (ih t).aestronglyMeasurable) (ih 0)
    ih'.aestronglyMeasurable bd (integrable_const B) diff).2
  simpa only [sourceCoeff_integral,H,H',g,zero_smul,add_zero] using der

theorem sourceCoeff_derivative (f : Spatial → ℝ) (hf : ContDiff ℝ ∞ f)
    (per : ∀ x y, wrap x = wrap y → f x = f y) (i : Fin 3) (n : Freq) :
    sourceCoeff (fun x => fderiv ℝ f x (Pi.single i (1:ℝ))) n =
      ((n i : ℝ):ℂ) * Complex.I * sourceCoeff f n := by
  have der := spatial_coefficient_hasDerivAt f hf n (Pi.single i 1)
  have eq (t : ℝ) : t • (Pi.single i (1:ℝ) : Spatial) = line 0 i t := by
    funext j
    simp [Pi.single_apply,line,mul_ite]
  simp_rw [sourceCoeff_shift f per,eq] at der
  have h := (phase_derivative n 0 i).mul_const (sourceCoeff f n)
  have hz : Series.phase 0 n = 1 := by simp [Series.phase,argument]
  rw [hz,one_mul] at h
  exact der.unique h

#print axioms sourceCoeff_shift
#print axioms sourceCoeff_derivative
end EMKG.Uniform.Torus
