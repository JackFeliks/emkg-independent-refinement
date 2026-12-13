import PhysicalTangentRegular
import ReadoutObstruction
import ExactPath

/-! The canonical history determines the full derivative state on the
compatible domain. In particular there is a Hamiltonian velocity readout
there, even though no such factor exists on an arbitrary ambient ball. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Repair.Midpoint

theorem recover_history (u : SpaceTime → State) (h : Compatible u) :
    state (asFields (canonical ∘ u)) = u :=
  state_fields u h

theorem canonical_history_injective (u v : SpaceTime → State)
    (hu : Compatible u) (hv : Compatible v) (eq : canonical ∘ u = canonical ∘ v) : u = v := by
  calc
    u = state (asFields (canonical ∘ u)) := (recover_history u hu).symm
    _ = state (asFields (canonical ∘ v)) := by rw [eq]
    _ = v := recover_history v hv

/-- This factor recovers every component from compatible histories.
It does not require that the history solve a time evolution equation. -/
theorem compatible_history_factor (κ e m : ℝ) :
    ∃ G : (SpaceTime → CanonicalPoint) → SpaceTime → State, ∀ u : SpaceTime → State,
      Compatible u → G (canonical ∘ u) = GravityEquation.rhs κ e m u := by
  refine ⟨fun v => GravityEquation.rhs κ e m (state (asFields v)),?_⟩
  intro u h
  exact congrArg (GravityEquation.rhs κ e m) (recover_history u h)

/-- Same codomain and input as the obstruction, restricted to the physical image. -/
theorem compatible_force_factor (κ e m : ℝ) (z : SpaceTime) :
    ∃ G : (SpaceTime → CanonicalPoint) → V, ∀ u : SpaceTime → State, Compatible u →
      G (canonical ∘ u) = (canonical (GravityEquation.rhs κ e m u z)).1.2 := by
  obtain ⟨F,hF⟩ := compatible_history_factor κ e m
  exact ⟨fun v => (canonical (F v z)).1.2,fun u h =>
    congrArg (fun w : SpaceTime → State => (canonical (w z)).1.2) (hF u h)⟩

/-- The nonzero spurious derivative of the obstruction cannot belong
to the compatible domain, regardless of amplitude. -/
theorem obstruction_excluded (X : V) (r : ℝ) (h : Compatible (Obstruction.constantState X r)) :
    r = 0 := by
  have d : spatialD (fields (Obstruction.constantState X r)).φ 0 0 = 0 := by
    simp [fields,Obstruction.constantState,spatialD]
  have eq := (congrFun (h.scalar 0) 0).trans d
  change (Pi.single (0 : I) (r,(0:ℝ)) : I → Plane) 0 = 0 at eq
  simpa using congrArg Prod.fst eq

/-- On regular compatible histories the factor coincides with the Euler
velocity of the actual Hamiltonian. This identity is pointwise in time. -/
theorem history_euler_factor (κ e m : ℝ) (hκ : κ ≠ 0) (u : SpaceTime → State)
    (h : Compatible u) (hf : RegularFields (fields u)) (z : SpaceTime)
    (hp : (q ((fields u).X z)).PosDef) :
    canonical (GravityEquation.rhs κ e m u z) =
      euler (continuumFlux κ e m (asFields (canonical ∘ u))) z := by
  have eq := canonical_rhs κ e m (fields u) hf z hκ hp
  rw [state_fields u h] at eq
  rw [eq,canonical_rate]
  rfl

theorem trial_readout (κ e m : ℝ) (hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) (h : Compatible (freeze u))
    (per : ∀ x y, wrap x = wrap y → u x = u y) :
    ∃ g : Fields, RegularFields g ∧ PeriodicFields g ∧
      state g = freeze u ∧
      (∀ z, fieldJet g z = rebuild (u z.2)) ∧
      (∀ t, canonical ∘ u = canonicalSlice g t) ∧
      (∀ t, canonical ∘ spatialRhs κ e m u =
        canonicalSlice (asFields (euler (continuumFlux κ e m g))) t) := by
  refine ⟨fields (freeze u),frozen_fields_regular u hu hp hn,frozen_fields_periodic u per,
    state_fields _ h,?_,fun _ => rfl,?_⟩
  · intro z
    rw [← rebuild_state,state_fields _ h]
    rfl
  · intro t
    exact funext fun x => rhs_canonical κ e m hκ u hu hp hn h (t,x)

#print axioms recover_history
#print axioms canonical_history_injective
#print axioms compatible_history_factor
#print axioms compatible_force_factor
#print axioms obstruction_excluded
#print axioms history_euler_factor
#print axioms trial_readout
end EMKG.Uniform.Torus.Family
