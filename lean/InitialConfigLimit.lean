import ConfigJoint
import VacuumNearInitial

/-! Small initial configuration is sufficient after restricting a prescribed
continuum solution to a possibly shorter positive interval. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

open Filter
open scoped Topology

open Family


open Length (flatX flat_q flat_N flat_safe)

theorem initial_limit (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ T : ℝ), κ ≠ 0 → e ≠ 0 → 0 < T →
      ∀ f : Fields, RegularFields f → PeriodicFields f → ContinuumLaw κ e μ T f →
      ConfigSmall s f δ 0 → ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ JointLimit κ e μ t f := by
  obtain ⟨δ,hδ,near⟩ := Length.initial_near s flatX flat_q flat_N flat_safe
  refine ⟨δ,hδ,?_⟩
  intro κ e μ T hκ he hT f hf pf law sm
  obtain ⟨t,ht,le,⟨a⟩⟩ := near T f hT hf pf sm
  have restrict : ContinuumLaw κ e μ t f :=
    fun u hu => law u ⟨hu.1,hu.2.trans le⟩
  exact ⟨t,ht,le,full_slab_limit s κ e μ t hκ he ord ht f hf pf restrict a⟩

#print axioms initial_limit
end EMKG.Full.PositiveStep
