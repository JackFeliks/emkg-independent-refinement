import Galerkin

/-! Exact products of continuous physical coefficients with finite
trigonometric polynomials, with no aliasing at the edge of the band. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}

def liftCoeff (f : Spatial → ℂ) (d : Freq) := mFourierCoeff (fun x => f (unwrap x)) d

theorem integrable_char {f : Spatial → ℂ} (h : Continuous f) (d : Freq) :
    Integrable (fun x => mFourier d x * f (unwrap x)) μ := by
  obtain ⟨B,hB⟩ := (show IsCompact cube from isCompact_Icc).exists_bound_of_continuousOn
    h.continuousOn
  have hm := (mFourier d).continuous.measurable.mul (h.measurable.comp measurable_unwrap)
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  have hd : ‖mFourier d x‖ ≤ 1 := ((mFourier d).norm_coe_le_norm x).trans_eq mFourier_norm
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (hB _ (unwrap_mem x))

theorem liftCoeff_add {f g : Spatial → ℂ} (hf : Continuous f) (hg : Continuous g) (d : Freq) :
    liftCoeff (fun x => f x + g x) d = liftCoeff f d + liftCoeff g d := by
  change (∫ x, mFourier (-d) x * (f (unwrap x) + g (unwrap x)) ∂μ) = _
  simp_rw [mul_add]
  exact integral_add (integrable_char hf _) (integrable_char hg _)

theorem liftCoeff_sum {ι : Type} [Fintype ι] {f : ι → Spatial → ℂ}
    (h : ∀ i, Continuous (f i)) (d : Freq) :
    liftCoeff (fun x => ∑ i, f i x) d = ∑ i, liftCoeff (f i) d := by
  change (∫ x, mFourier (-d) x * (∑ i, f i (unwrap x)) ∂μ) = _
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ (fun i _ => integrable_char (h i) (-d))

theorem liftCoeff_shift (f : Spatial → ℝ) (d j : Freq) (c : ℂ) :
    liftCoeff (fun x => (f x:ℂ) * (phase x j * c)) d = sourceCoeff f (d-j) * c := by
  change (∫ x, mFourier (-d) x * ((f (unwrap x):ℂ) * (phase (unwrap x) j * c)) ∂μ) =
    (∫ x, mFourier (-(d-j)) x * (f (unwrap x):ℂ) ∂μ) * c
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← character j (unwrap x),wrap_unwrap,show -(d-j) = -d+j by abel,mFourier_add]
  ring

theorem phase_continuous (d : Freq) : Continuous (fun x : Spatial => phase x d) := by
  unfold phase PositiveStep.argument
  fun_prop

theorem liftCoeff_finite {ι : Type} [Fintype ι] {f : Spatial → ℝ} (hf : Continuous f)
    (ξ : ι → Freq) (v : ι → ℂ) (d : Freq) :
    liftCoeff (fun x => (f x:ℂ) * (∑ j, phase x (ξ j) * v j)) d =
      ∑ j, sourceCoeff f (d-ξ j) * v j := by
  simp_rw [Finset.mul_sum]
  rw [liftCoeff_sum (f:=fun j x => (f x:ℂ) * (phase x (ξ j) * v j))
    (fun j => (Complex.continuous_ofReal.comp hf).mul ((phase_continuous _).mul continuous_const))]
  exact Finset.sum_congr rfl fun j _ => liftCoeff_shift _ _ _ _

#print axioms integrable_char
#print axioms liftCoeff_add
#print axioms liftCoeff_sum
#print axioms liftCoeff_shift
#print axioms liftCoeff_finite
end EMKG.Uniform.Torus.Family
