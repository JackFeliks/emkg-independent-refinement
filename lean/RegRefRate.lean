import RegRefActual

/-! Independent mesh cutoffs for the strengthened comparison, from the
continuum law and the smooth near-flat hypothesis alone. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Repair.Midpoint (mid)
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

theorem reg_ref_near_flat (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    RegRefRate U κ e μ t B f := by
  apply reg_ref_actual b s U κ e μ t B hκ he hp ht hB ord split fp f hf pf ui law a
  intro R hR
  obtain ⟨D,W,d,_,_,r,_,_,_,hr,_,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨_,Q,_,hQ,_,_,stages⟩ := observation_bounds b κ e μ t s d ord hκ f hf pf
  obtain ⟨V,hV,speed⟩ := direct_speed b κ e μ s d ord hκ
  obtain ⟨L,hL,read⟩ := band_readout b s ord κ U d
  obtain ⟨P,hP,length⟩ := near_flat_length b s κ e μ t hκ ord f hf pf law a
  obtain ⟨G,hG,edge⟩ := near_flat_edge_length b s κ e μ t hκ ord f hf pf law a
  obtain ⟨δ,hδ,tests⟩ := length R hR
  obtain ⟨η,hη,extra⟩ := edge R hR
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hR hr
  refine ⟨L+V+Q,2*P+Q,2*Q+2*(P+G),min (min δ η) δ₁,0,
    by positivity,by positivity,lt_min (lt_min hδ hη) hδ₁,?_⟩
  intro N k hk sk time m hm kt w stage n one space third inside
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨skδ,skη⟩ := le_min_iff.mp (le_min_iff.mp sk).1
  have length₀ := tests N k hk skδ time m hm kt w stage
  have length₁ := extra N k hk skη time m hm kt w stage
  obtain ⟨x,_,_,valid,close,i,hi,rfl⟩ := stage
  have hw := (valid.2 i hi).1
  have hd : avg (x i) (x (i+1)) ∈ D m := by
    have near := (avg_near_path hi close).trans (small k hk (le_min_iff.mp sk).2)
    simpa only [add_sub_cancel] using (ref pm hk time kt).strong i hi _ near
  obtain ⟨_,⟨p⟩⟩ := d.build κ e μ
  have t0 := (mul_nonneg (Nat.cast_nonneg _) hk.le).trans time
  constructor
  · exact direct_test b κ e μ t L P Q V s n m _ hκ he hL hP hQ hV t0 one space hw
      (p.chart.pos (ix _ hd)) (p.chart.lapse (ix _ hd)) (read m n _ hd inside)
      length₀ (stages n m pm _ hw hd) (speed n m _ hw hd)
  · exact cubic_test b κ e μ t P G Q s n m _ hκ he hP hG hQ t0 one third hw
      (p.chart.pos (ix _ hd)) (p.chart.lapse (ix _ hd)) length₀ length₁ (stages n m pm _ hw hd)

theorem reg_ref_independent (s : ℕ) (U : Region) (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    RegRefRate U κ e μ t B f :=
  reg_ref_near_flat (Module.finBasis ℝ State) s U κ e μ t B hκ he hp ht hB ord
    (Length.hamiltonian_split U κ e μ he) lattice_fixed_point f hf pf ui law a

theorem reg_ref_solution_rate (s : ℕ) (κ e μ T : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f)
    (law : ContinuumLaw κ e μ T f) (a : Family.NearFlat s T f)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ U : Region, (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
       InChart U f T ∧ RegRefRate U κ e μ T B f := by
  obtain ⟨U,hp,ht,ui⟩ := Length.auto_chart ord hf pf a
  exact ⟨U,hp,ht,ui,reg_ref_independent s U κ e μ T B hκ he hp ht hB ord f hf pf ui law a⟩

#print axioms reg_ref_solution_rate

end EMKG.Full.PositiveStep

