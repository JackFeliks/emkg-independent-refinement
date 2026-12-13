import GravityEquationClosed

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

open CoupledSymbol (State)

/-! Explicit description of the image of the physical first-order
variables. These are defining derivative identities, separate from the
Einstein constraints and the electromagnetic Gauss constraint. -/

def fields (u : SpaceTime → State) : Fields where
  X z := (unpack (u z).1).1
  P z := (u z).2.1.1
  A i z := (u z).2.2.1 i
  φ z := (unpack (u z).1).2
  E i z := (u z).2.2.2.2.2.1 i
  p z := (u z).2.2.2.1

theorem fields_state (f : Fields) : fields (state f) = f := by
  have x : (fun z => (unpack (state f z).1).1) = f.X :=
    funext fun z => congrArg (fun y : V × Plane => y.1) (unpack_pack (f.X z,f.φ z))
  have φ : (fun z => (unpack (state f z).1).2) = f.φ :=
    funext fun z => congrArg (fun y : V × Plane => y.2) (unpack_pack (f.X z,f.φ z))
  unfold fields
  rw [x,φ]
  rfl

theorem fields_regular (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u)
    (hd : ∀ z, 0 < (q ((fields u).X z)).det)
    (hn : ∀ z, 0 < N ((fields u).X z)) : RegularFields (fields u) := by
  have h := unpack.contDiff.comp hu.fst
  exact ⟨h.fst,hu.snd.fst.fst,contDiff_pi.mp hu.snd.snd.fst,h.snd,
    contDiff_pi.mp hu.snd.snd.snd.snd.snd.fst,hu.snd.snd.snd.fst,hd,hn⟩

theorem fields_periodic (u : SpaceTime → State) (p : FieldPeriodic u) :
    PeriodicFields (fields u) := by
  constructor
  · intro t x y h
    exact congrArg (fun z : State => (unpack z.1).1) (p t x y h)
  · intro t x y h
    exact congrArg (fun z : State => z.2.1.1) (p t x y h)
  · intro i t x y h
    exact congrArg (fun z : State => z.2.2.1 i) (p t x y h)
  · intro t x y h
    exact congrArg (fun z : State => (unpack z.1).2) (p t x y h)
  · intro i t x y h
    exact congrArg (fun z : State => z.2.2.2.2.2.1 i) (p t x y h)
  · intro t x y h
    exact congrArg (fun z : State => z.2.2.2.1) (p t x y h)

def magnetic (f : Fields) (z : SpaceTime) : MatterSymbol.Vec :=
  let d := fun i j => spatialD (f.A j) z i
  ![d 1 2-d 2 1,d 2 0-d 0 2,d 0 1-d 1 0]

structure Compatible (u : SpaceTime → State) : Prop where
  gravity : ∀ z, (u z).2.1.2 = spatialD (fields u).X z
  scalar : ∀ z, (u z).2.2.2.2.1 = spatialD (fields u).φ z
  curl : ∀ z, (u z).2.2.2.2.2.2 = magnetic (fields u) z

theorem compatible_state (f : Fields) : Compatible (state f) := by
  constructor <;> intro z <;> rw [fields_state] <;> rfl

theorem state_fields (u : SpaceTime → State) (h : Compatible u) : state (fields u) = u := by
  funext z
  exact Prod.ext (pack_unpack (u z).1) (Prod.ext (Prod.ext rfl (h.gravity z).symm)
    (Prod.ext rfl (Prod.ext rfl (Prod.ext (h.scalar z).symm (Prod.ext rfl (h.curl z).symm)))))

theorem image_iff (u : SpaceTime → State) :
    Compatible u ↔ ∃! f : Fields, state f = u := by
  constructor
  · intro h
    refine ⟨fields u,state_fields u h,?_⟩
    intro g hg
    rw [← hg,fields_state]
  · rintro ⟨f,rfl,_⟩
    exact compatible_state f

theorem compatible_iff (κ e μ τ : ℝ) (u : SpaceTime → State) (h : Compatible u)
    (hu : ContDiff ℝ ∞ u) (hd : ∀ z, 0 < (q ((fields u).X z)).det)
    (hn : ∀ z, 0 < N ((fields u).X z)) (hκ : κ ≠ 0)
    (hp : ∀ t ∈ Set.Icc 0 τ, ∀ x : Spatial, (q ((fields u).X (t,x))).PosDef) :
    FirstOrderLaw κ e μ τ u ↔ ContinuumLaw κ e μ τ (fields u) := by
  rw [continuum_iff κ e μ τ _ (fields_regular u hu hd hn) hκ hp,state_fields u h]

#print axioms fields_state
#print axioms fields_regular
#print axioms fields_periodic
#print axioms compatible_state
#print axioms state_fields
#print axioms image_iff
#print axioms compatible_iff
end EMKG.Full.GravityEquation
