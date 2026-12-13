import StageLength

/-! The length hypothesis of direct_limit, with P chosen before R and cutoff zero. -/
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

variable {α : Type} [Fintype α]

open Family


theorem near_flat_length (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ t : ℝ)
    (hκ : κ ≠ 0) (ord : 4 ≤ s) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ R : ℝ, 0 ≤ R → ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, 0 < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ w, Reached b s κ e μ f R k N m w →
      ResidualBound κ e μ t P (GravityEquation.fields (freeze (poly b (s+2) w))) := by
  obtain ⟨D,W,d,_,kw,r,ρ,_,_,hr,hρ,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨P,hP,uniform⟩ := Length.stage_length b s ord κ e μ t d kw
  refine ⟨P,hP,?_⟩
  intro R hR
  obtain ⟨δ,hδ,small⟩ := close_window hR hr
  refine ⟨δ,hδ,?_⟩
  intro N k hk sk time m hm kt w stage
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨x,_,_,valid,close,i,hi,rfl⟩ := stage
  have near := (avg_near_path hi close).trans (small k hk sk)
  refine uniform m _ (valid.2 i hi).1 ?_ ?_
  · simpa only [add_sub_cancel] using (ref pm hk time kt).strong i hi _ near
  · exact (ref pm hk time kt).weak i hi _ near _ (by
      rw [add_sub_cancel,sub_self,map_zero,norm_zero]
      exact hρ.le)

theorem near_flat_rate (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    Rate U κ e μ t B f := by
  apply direct_limit b s U κ e μ t B hκ he hp ht hB ord split fp f hf pf ui law a
  obtain ⟨P,hP,length⟩ := near_flat_length b s κ e μ t hκ ord f hf pf law a
  intro R hR
  obtain ⟨δ,hδ,h⟩ := length R hR
  exact ⟨P,δ,0,hP,hδ,h⟩

#print axioms near_flat_length
#print axioms near_flat_rate
end EMKG.Full.PositiveStep
