import IntegralVariation
import PhysicalFlux

/-! First variation of the continuum Hamiltonian integrated over a
fundamental cell. This step precedes spatial integration by parts. -/
noncomputable section
namespace EMKG.Full
open MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

/-- At fixed time, a continuous perturbation of the observed fields
has the first variation given by the continuum flux pairing. -/
theorem continuum_variation (κ e μ : ℝ) (f u : Fields) (hf : RegularFields f)
    (hu : Continuous (fieldJet u)) (t : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ x in cube,
        continuumDensity κ e μ (fieldJet f (t,x) + r • fieldJet u (t,x)))
      (∫ x in cube, odot (continuumFlux κ e μ f (t,x)) (fieldJet u (t,x))) 0 := by
  simp only [continuumFlux, represent_pair]
  have ht : Continuous (fun x : Spatial => (t,x)) := continuous_const.prodMk continuous_id
  exact integral_line_deriv (continuumDensity κ e μ) (fun x => fieldJet f (t,x))
    (fun x => fieldJet u (t,x)) ((fieldJet_continuous f hf).comp ht) (hu.comp ht)
    (fun x _ => (continuumDensity_smooth κ e μ f hf (t,x)).of_le (by simp))

#print axioms continuum_variation
end EMKG.Full
