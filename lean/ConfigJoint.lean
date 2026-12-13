import FullSlab
import VacuumCenter
import VacuumNearThreshold

/-! Continuum-only sufficient condition. The smallness threshold applies to
the ten configuration variables, and is chosen before the fields. -/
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


open EMKG.Uniform.Series
open Length (flatX flat_q flat_N flat_safe)

def ConfigSmall (s : ℕ) (f : Fields) (δ t : ℝ) : Prop :=
  Cap (s+2) (Family.gravitySpectrum flatX (fun x => GravityEquation.state f (t,x))) δ

def JointLimit (κ e μ T : ℝ) (f : Fields) : Prop :=
  ∀ B : ℝ, 0 ≤ B →
    ∃ (U : Region) (b : ℝ), 0 ≤ b ∧
      Tendsto (jointError T b) ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) ∧
      ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ x₀ : Phase (Grid n),
        observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
        SlabBranch U κ e μ T f n N (jointError T b (n,N)) x₀

theorem small_slab_limit (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ T : ℝ), κ ≠ 0 → e ≠ 0 → 0 < T →
      ∀ f : Fields, RegularFields f → PeriodicFields f → ContinuumLaw κ e μ T f →
      (∀ t ∈ Icc 0 T, ConfigSmall s f δ t) → JointLimit κ e μ T f := by
  obtain ⟨δ,hδ,near⟩ := Length.near_threshold s flatX flat_q flat_N flat_safe
  refine ⟨δ,hδ,?_⟩
  intro κ e μ T hκ he hT f hf pf law sm
  obtain ⟨a⟩ := near T f sm
  exact full_slab_limit s κ e μ T hκ he ord hT f hf pf law a

#print axioms small_slab_limit
end EMKG.Full.PositiveStep
