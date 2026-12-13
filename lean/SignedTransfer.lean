import SignedCanonical
import ZeroLength
import TimeSampling
import ContinuumTube

/-! The profiles, reference phase and both canonical endpoints are constructed
from the six continuum fields, with the chart required only at zero width. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000

/-- Continuum observation in the same ambient space as the measured jet.
The two orientations coincide, and the complementary derivative vanishes. -/
def continuumObservation (f : Fields) (z : SpaceTime) : Jet :=
  let j := identify (fieldJet f z)
  (0,j.1,j.2.1,j.2.2,j.2.2)

def InChart (U : Region) (f : Fields) (τ : ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, continuumObservation f (t,x) ∈ interior U.S

theorem fullProfile_zero (f : Fields) (hf : RegularFields f) (t : ℝ) (x : Spatial) :
    fullProfile f (t,0,x) = continuumObservation f (t,x) := by
  simp only [fullProfile,neg_zero,observation_zero f hf,continuumObservation]

theorem construct_transfer (U : Region) (κ e μ τ : ℝ) (he : e ≠ 0)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : ContinuumLaw κ e μ τ f) (hi : InChart U f τ) :
    ∃ a : ℝ, PeriodicTransfer U κ e μ τ a (fullProfile f) (signedTime f)
      (hamiltonianVelocity κ e μ f) (samplePhase f) := by
  have H (t : ℝ) (ht : t ∈ Icc 0 τ) (x : Spatial) (hx : x ∈ cube) :
      fullProfile f (t,0,x) ∈ interior U.S := by
    rw [fullProfile_zero f hf]
    exact hi t ht x hx
  obtain ⟨a,ha,ha'⟩ := continuum_tube U f hf τ H
  refine ⟨a,ha,fun p _ => ((fullProfile_smooth f hf).of_le (by simp)).contDiffAt,
    ha',?_,fullProfile_periodic f hf hp,?_,?_,?_⟩
  · intro z _
    exact (contDiff_infty.mp ((signedTime_smooth f hf).sub
      (hamiltonianVelocity_smooth κ e μ f hf)) 3).contDiffAt
  · intro s _ t h x y hxy
    exact congrArg₂ (· - ·) (signedTime_periodic f hf hp s t h x y hxy)
      (hamiltonianVelocity_periodic κ e μ f hf hp s t h x y hxy)
  · rintro ⟨t,h,x⟩ hm
    exact on_solution_zero κ e μ f hf law t hm.1 h x
  · exact Eventually.of_forall fun n t _ =>
      ⟨fun x => Eventually.of_forall fun r => fullProfile_sample f hf hp n r x,
        samplePhase_deriv f hf n t,signed_canonical κ e μ f hf hp he n t⟩

#print axioms fullProfile_zero
#print axioms construct_transfer
end EMKG.Full
