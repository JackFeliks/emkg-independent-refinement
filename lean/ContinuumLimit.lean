import SignedTransfer

/-! No grid-dependent hypotheses. The reference is the prescribed sampling
of the given continuum solution. The observed-jet target is computed from its
ordinary derivatives and raw curl. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (q)
open scoped Topology
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

def ContinuumConclusion (U : Region) (κ e μ τ : ℝ) (f : Fields) : Prop :=
  ∃ (C D : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)), 0 ≤ C ∧ 0 ≤ D ∧
    (∀ᶠ n in atTop, Solves (moves n) (spacing n) κ e μ U (samplePhase f n) τ C
        (samplePhase f n 0) (u n) ∧
      ∀ p ∈ Icc 0 τ ×ˢ cube,
        ‖reconstruct n (u n) p - continuumObservation f p‖^2 ≤ D * spacing n) ∧
    TendstoUniformlyOn (fun n => rms n (u n) (samplePhase f n)) (fun _ => 0) atTop (Icc 0 τ) ∧
    TendstoUniformlyOn (fun n => reconstruct n (u n)) (continuumObservation f)
      atTop (Icc 0 τ ×ˢ cube)

theorem physical_continuum_limit (U : Region) (κ e μ τ : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hq : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : ContinuumLaw κ e μ τ f) (hi : InChart U f τ) :
    ContinuumConclusion U κ e μ τ f := by
  obtain ⟨_,data⟩ := construct_transfer U κ e μ τ he f hf hp law hi
  obtain ⟨C,D,u,hC,hD,hsol,hr,hu⟩ := reconstructed_limit hκ he hτ hq ht data
  have H : (fun p : SpaceTime => fullProfile f (p.1,0,p.2)) = continuumObservation f :=
    funext fun p => fullProfile_zero f hf p.1 p.2
  rw [H] at hu
  refine ⟨C,D,u,hC,hD,?_,hr,hu⟩
  filter_upwards [hsol] with n hn
  refine ⟨hn.1,?_⟩
  rintro ⟨t,x⟩ h
  rw [← fullProfile_zero f hf t x]
  exact hn.2 (t,x) h

#print axioms physical_continuum_limit
end EMKG.Full
