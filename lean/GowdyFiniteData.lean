import GowdyFourier
import GowdyCauchyData

noncomputable section
namespace EMKG.Full.Geometry.Gowdy.FourierData
open Real Set
open scoped Real ContDiff
variable {N : ℕ} (d : FourierData N)

def scalarWave : Potential.ScalarWave := ⟨d.φ,d.smooth,d.periodic,d.inactive,d.wave⟩

theorem initial_smooth : ContDiff ℝ ∞ d.initialValue ∧ ContDiff ℝ ∞ d.initialRate := by
  constructor
  · unfold initialValue; fun_prop
  · unfold initialRate; fun_prop

theorem initial_periodic : Function.Periodic d.initialValue (2*π) ∧ Function.Periodic d.initialRate (2*π) := by
  have P {F : S} {h : ℝ → ℝ} (per : FieldPeriodic F)
      (eq : ∀ x : Spatial, F (0,x)=h (x 0)) : Function.Periodic h (2*π) := by
    intro x
    rw [← eq (fun _ => x+2*π),← eq (fun _ => x)]
    apply per
    intro i
    exact ⟨1,by simp⟩
  exact ⟨P d.periodic (fun x => (d.initial x).1),
    P (field_derivative_periodic d.smooth d.periodic timeAxis) (fun x => (d.initial x).2)⟩

def data (C : ℝ) (balance : (∫ x in 0..2*π, d.initialRate x*deriv d.initialValue x)=0) : ScalarCauchy :=
  ⟨d.initialValue,d.initialRate,C,d.initial_smooth.1,d.initial_smooth.2,
    d.initial_periodic.1,d.initial_periodic.2,balance⟩

def profile (κ C : ℝ) (balance : (∫ x in 0..2*π, d.initialRate x*deriv d.initialValue x)=0) : Profile κ :=
  (d.data C balance).develop κ d.scalarWave d.initial

theorem profile_initial (κ C : ℝ) (balance : (∫ x in 0..2*π, d.initialRate x*deriv d.initialValue x)=0)
    (x : Spatial) : fieldValue (d.profile κ C balance).fields (0,x) = (d.data C balance).point κ (x 0) :=
  (d.data C balance).induced κ d.scalarWave d.initial x

end EMKG.Full.Geometry.Gowdy.FourierData
