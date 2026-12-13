import SlabAgreement
import PhaseLimit

noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (q)
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 140000

theorem conclusion_local {U : Region} {κ e μ τ : ℝ} {f g : Fields}
    (hτ : 0 ≤ τ) (h : ∀ t ∈ Icc 0 τ, AgreeAt t f g)
    (eg : ContinuumConclusion U κ e μ τ g) : ContinuumConclusion U κ e μ τ f := by
  obtain ⟨C,D,u,hC,hD,sol,rmsLim,jetLim⟩ := eg
  have eq (p : SpaceTime) (hp : p ∈ Icc 0 τ ×ˢ cube) :
      continuumObservation f p = continuumObservation g p := by
    rcases p with ⟨t,x⟩
    simp only [continuumObservation, (h t hp.1).jets x]
  refine ⟨C,D,u,hC,hD,?_,rmsLim.congr ?_,jetLim.congr_right (fun p hp => (eq p hp).symm)⟩
  · filter_upwards [sol] with n hn
    refine ⟨?_,fun p hp => by rw [eq p hp]; exact hn.2 p hp⟩
    rw [(h 0 ⟨le_rfl,hτ⟩).samples n]
    have H := hn.1
    refine ⟨H.initial,H.canonical,H.unique,H.admissible,H.conserved,?_⟩
    intro t ht
    rw [(h t ht).samples n]
    exact H.accuracy t ht
  · refine Eventually.of_forall fun n t ht => ?_
    rw [rms,rms,(h t ht).samples n]

theorem variational_continuum_limit (U : Region) (κ e μ τ : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hq : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ τ f) (hi : InChart U f τ) :
    PhaseConclusion U κ e μ τ f :=
  (physical_continuum_limit U κ e μ τ hκ he hτ hq ht f hf hp
    ((variational_iff κ e μ f hf hp τ).mp law) hi).phase

#print axioms conclusion_local
#print axioms variational_continuum_limit
end EMKG.Full
