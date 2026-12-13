import Torus

/-! A measurable choice of physical coordinates for all points of
the normalized torus. The Fourier series agree at these representatives,
without any ambiguity at the endpoints. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def unitLift : Point ≃ᵐ {x : Spatial // ∀ i, x i ∈ Set.Ioc (0:ℝ) (0+1)} :=
  measurableEquivPiIoc (fun _ : Fin 3 => 0)

def unwrap (x : Point) : Spatial := fun i => (unitLift x).1 i * (2*π)

theorem measurable_unwrap : Measurable unwrap := by
  refine measurable_pi_lambda _ fun i => ?_
  exact ((measurable_pi_apply i).comp (measurable_subtype_coe.comp unitLift.measurable)).mul_const _

theorem unwrap_mem (x : Point) : unwrap x ∈ cube := by
  constructor
  · intro i
    exact mul_nonneg ((unitLift x).2 i).1.le (by positivity)
  · intro i
    refine mul_le_of_le_one_left (by positivity : 0 ≤ 2*π) ?_
    simpa only [zero_add] using ((unitLift x).2 i).2

theorem wrap_unwrap (x : Point) : wrap (unwrap x) = x := by
  have eq : wrap (unwrap x) = unitLift.symm (unitLift x) := by
    funext j
    change ((((unitLift x).1 j * (2*π)) / (2*π) : ℝ) : UnitAddCircle) =
      (((unitLift x).1 j : ℝ) : UnitAddCircle)
    rw [mul_div_cancel_right₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
  exact eq.trans (unitLift.symm_apply_apply x)

theorem kernel_unwrap {a : Freq → ℂ} (h : Summable (fun n => ‖a n‖)) (x : Point) :
    kernel a x = Series.synth a (unwrap x) := by
  simpa only [wrap_unwrap] using kernel_physical h (unwrap x)

theorem integral_unwrap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Spatial → E) :
    (∫ x, f (unwrap x) ∂μ) =
      ∫ x in {x : Spatial | ∀ i, x i ∈ Set.Ioc (0:ℝ) 1}, f (fun j => x j * (2*π)) := by
  refine (integral_preimage (fun x => f (unwrap x)) (fun _ : Fin 3 => 0)).trans ?_
  simp only [zero_add]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
  intro x hx
  have h : ∀ i, x i ∈ Set.Ioc (0:ℝ) (0+1) := by simpa only [zero_add,Set.mem_setOf] using hx
  change f (unwrap (unitLift.symm ⟨x,h⟩)) = _
  unfold unwrap
  rw [unitLift.apply_symm_apply]

#print axioms measurable_unwrap
#print axioms unwrap_mem
#print axioms wrap_unwrap
#print axioms kernel_unwrap
#print axioms integral_unwrap

end EMKG.Uniform.Torus
