import GravityEquationRebuild
import CoupledLower

noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open CoupledSymbol (State BLinear SLinear flat)

/-! Quasilinear form on the physical image of the state map. Equivalence
is proved on genuine fields. No existence of a smooth solution from
arbitrary data is asserted by this reduction. -/

def rhs (κ e μ : ℝ) (u : SpaceTime → State) (z : SpaceTime) : State :=
  coupledSource κ e μ (rebuild (u z)) +
    ∑ i, BLinear κ e μ (rebuild (u z)) (axis i) (spatialD u z i)

def FirstOrderLaw (κ e μ τ : ℝ) (u : SpaceTime → State) : Prop :=
  ∀ t ∈ Set.Icc 0 τ, ∀ x : Spatial, fderiv ℝ u (t,x) timeAxis = rhs κ e μ u (t,x)

theorem canonical_rhs (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime)
    (hκ : κ ≠ 0) (hp : (q (f.X z)).PosDef) :
    rhs κ e μ (state f) z = coupledRate (euler (continuumFlux κ e μ f)) z := by
  rw [rhs,rebuild_state]
  exact (canonical_coupled κ e μ f hf z hκ hp).symm

theorem continuum_iff (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f) (hκ : κ ≠ 0)
    (hp : ∀ t ∈ Set.Icc 0 τ, ∀ x : Spatial, (q (f.X (t,x))).PosDef) :
    ContinuumLaw κ e μ τ f ↔ FirstOrderLaw κ e μ τ (state f) := by
  constructor
  · intro law t ht x
    rw [rhs,rebuild_state]
    exact continuum_coupled κ e μ τ f hf law t ht x hκ (hp t ht x)
  · intro law t ht x
    have h := law t ht x
    rw [state_time f hf,canonical_rhs κ e μ f hf _ hκ (hp t ht x)] at h
    simpa only [canonical_rate] using congrArg canonical h

theorem symmetric (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime)
    (hκ : κ ≠ 0) (hp : (q (f.X z)).PosDef) (u v : State) (ξ : I → ℝ) :
    let j := rebuild (state f z)
    SLinear κ e μ j u v = SLinear κ e μ j v u ∧
    SLinear κ e μ j u (BLinear κ e μ j ξ v) = SLinear κ e μ j v (BLinear κ e μ j ξ u) := by
  rw [rebuild_state]
  exact ⟨CoupledSymbol.swap κ e μ _ hp (hf.lapse _) _ _,
    CoupledSymbol.flux κ e μ hκ _ hp (hf.lapse _) _ _ _⟩

theorem compact_lower (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (hκ : κ ≠ 0)
    (K : Set SpaceTime) (hc : IsCompact K)
    (hp : ∀ z ∈ K, (q (f.X z)).PosDef) (ht : ∀ z ∈ K, Timelike (f.X z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ∀ u : State,
      c * flat u ≤ SLinear κ e μ (rebuild (state f z)) u u := by
  have h := hc.image (jet_regular f hf).continuous
  obtain ⟨c,hc',lower⟩ := CoupledSymbol.uniform κ e μ hκ (fieldJet f '' K) h
    (by rintro _ ⟨z,hz,rfl⟩; exact hp z hz)
    (by rintro _ ⟨z,_,rfl⟩; exact hf.lapse z)
    (by rintro _ ⟨z,hz,rfl⟩; exact ht z hz)
  refine ⟨c/17,by positivity,?_⟩
  intro z hz u
  rw [rebuild_state]
  refine le_trans ?_ (lower _ ⟨z,hz,rfl⟩ u)
  exact (mul_le_mul_of_nonneg_left (CoupledSymbol.flat_le u)
    (show (0:ℝ) ≤ c/17 by positivity)).trans_eq (by ring)

#print axioms canonical_rhs
#print axioms continuum_iff
#print axioms symmetric
#print axioms compact_lower
end EMKG.Full.GravityEquation
