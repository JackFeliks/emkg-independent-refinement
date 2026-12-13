import TorusSource

/-! Linearity and reality of physical-period Fourier coefficients.
Measurable representatives range over one fixed compact cube. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real ComplexConjugate ContDiff Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576


theorem sourceCoeff_integral (f : Spatial → ℝ) (n : Freq) :
    sourceCoeff f n = ∫ x : Point, mFourier (-n) x * (f (unwrap x) : ℂ) ∂μ := rfl

theorem norm_character (n : Freq) (x : Point) :
    ‖mFourier n x‖ = 1 := by
  rw [← wrap_unwrap x,character,Series.phase,Complex.norm_exp_ofReal_mul_I]

theorem source_integrable {f : Spatial → ℝ} (hf : Continuous f) (n : Freq) :
    Integrable (fun x : Point => mFourier (-n) x * (f (unwrap x) : ℂ)) μ := by
  have hc : IsCompact cube := isCompact_Icc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine (integrable_const B).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((mFourier (-n)).continuous.measurable.mul
      (Complex.continuous_ofReal.measurable.comp (hf.measurable.comp measurable_unwrap))).aestronglyMeasurable
  · rw [norm_mul,norm_character,one_mul,Complex.norm_real]
    exact hB _ (unwrap_mem x)

theorem sourceCoeff_neg (f : Spatial → ℝ) (n : Freq) : sourceCoeff f (-n) = star (sourceCoeff f n) := by
  change _ = conj (sourceCoeff f n)
  rw [sourceCoeff_integral,sourceCoeff_integral,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,Complex.conj_ofReal,← mFourier_neg]

theorem sourceCoeff_add {f g : Spatial → ℝ} (hf : Continuous f) (hg : Continuous g) (n : Freq) :
    sourceCoeff (fun x => f x + g x) n = sourceCoeff f n + sourceCoeff g n := by
  simp only [sourceCoeff_integral,Complex.ofReal_add,mul_add]
  exact integral_add (source_integrable hf n) (source_integrable hg n)

theorem sourceCoeff_sub {f g : Spatial → ℝ} (hf : Continuous f) (hg : Continuous g) (n : Freq) :
    sourceCoeff (fun x => f x - g x) n = sourceCoeff f n - sourceCoeff g n := by
  simp only [sourceCoeff_integral,Complex.ofReal_sub,mul_sub]
  exact integral_sub (source_integrable hf n) (source_integrable hg n)

theorem sourceCoeff_sum {α : Type} [Fintype α] {f : α → Spatial → ℝ}
    (hf : ∀ i, Continuous (f i)) (n : Freq) :
    sourceCoeff (fun x => ∑ i, f i x) n = ∑ i, sourceCoeff (f i) n := by
  simp only [sourceCoeff_integral,Complex.ofReal_sum,Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => source_integrable (hf i) n)

theorem sourceCoeff_mul (c : ℝ) (f : Spatial → ℝ) (n : Freq) :
    sourceCoeff (fun x => c * f x) n = (c:ℂ) * sourceCoeff f n := by
  rw [sourceCoeff_integral,sourceCoeff_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul,mul_left_comm]

#print axioms sourceCoeff_neg
#print axioms sourceCoeff_add
#print axioms sourceCoeff_sub
#print axioms sourceCoeff_sum
#print axioms sourceCoeff_mul
end EMKG.Uniform.Torus
