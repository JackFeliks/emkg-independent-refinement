import PhysicalTangentSlice

/-! A spatial test for each compatible derivative, written as a linear
observation of the 69-component state. For the magnetic component the
cyclic indices encode the alternating difference of two derivatives. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Repair.Midpoint

namespace DerivativeProbe

def grav : State →ₗ[ℝ] V where
  toFun v := (unpack v.1).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradGrav (i : Fin 3) : State →ₗ[ℝ] V where
  toFun v := v.2.1.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scalar : State →ₗ[ℝ] Plane where
  toFun v := (unpack v.1).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gradScalar (i : Fin 3) : State →ₗ[ℝ] Plane where
  toFun v := v.2.2.2.2.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def potential (i : Fin 3) : State →ₗ[ℝ] ℝ where
  toFun v := v.2.2.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mag (i : Fin 3) : State →ₗ[ℝ] ℝ where
  toFun v := v.2.2.2.2.2.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def observedD (u : Spatial → State) (L : State →ₗ[ℝ] E) (i : Fin 3) (x : Spatial) : E :=
  fderiv ℝ (fun y => L (u y)) x (Pi.single i (1:ℝ))

theorem observed_smooth (u : Spatial → State) (hu : ContDiff ℝ ∞ u) (L : State →ₗ[ℝ] E) :
    ContDiff ℝ ∞ (fun y => L (u y)) :=
  (LinearMap.toContinuousLinearMap L).contDiff.comp hu

theorem frozenD (u : Spatial → State) (hu : ContDiff ℝ ∞ u) (L : State →ₗ[ℝ] E)
    (z : SpaceTime) (i : Fin 3) :
    spatialD (fun z : SpaceTime => L (u z.2)) z i = observedD u L i z.2 :=
  spatialD_freeze (fun y => L (u y)) ((observed_smooth u hu L).differentiable (by simp)) z i

structure Identities (u : Spatial → State) : Prop where
  gravity : ∀ i x, observedD u grav i x = gradGrav i (u x)
  scalarField : ∀ i x, observedD u scalar i x = gradScalar i (u x)
  curl : ∀ i x, observedD u (potential (i+2)) (i+1) x -
    observedD u (potential (i+1)) (i+2) x = mag i (u x)

theorem iff_compatible (u : Spatial → State) (hu : ContDiff ℝ ∞ u) :
    Compatible (freeze u) ↔ Identities u := by
  have hx (z : SpaceTime) (i : Fin 3) :
      spatialD (fields (freeze u)).X z i = observedD u grav i z.2 :=
    frozenD u hu grav z i
  have hs (z : SpaceTime) (i : Fin 3) :
      spatialD (fields (freeze u)).φ z i = observedD u scalar i z.2 :=
    frozenD u hu scalar z i
  have ha (z : SpaceTime) (i : Fin 3) :
      magnetic (fields (freeze u)) z i = observedD u (potential (i+2)) (i+1) z.2 -
        observedD u (potential (i+1)) (i+2) z.2 := by
    have d (j k : Fin 3) : spatialD ((fields (freeze u)).A j) z k =
        observedD u (potential j) k z.2 := frozenD u hu (potential j) z k
    fin_cases i
    · exact congrArg₂ (· - ·) (d 2 1) (d 1 2)
    · exact congrArg₂ (· - ·) (d 0 2) (d 2 0)
    · exact congrArg₂ (· - ·) (d 1 0) (d 0 1)
  constructor
  · intro h
    exact ⟨fun i x => (hx (0,x) i).symm.trans (congrFun (h.gravity (0,x)).symm i),
      fun i x => (hs (0,x) i).symm.trans (congrFun (h.scalar (0,x)).symm i),
      fun i x => (ha (0,x) i).symm.trans (congrFun (h.curl (0,x)).symm i)⟩
  · intro h
    exact ⟨fun z => funext fun i => ((hx z i).trans (h.gravity i z.2)).symm,
      fun z => funext fun i => ((hs z i).trans (h.scalarField i z.2)).symm,
      fun z => funext fun i => ((ha z i).trans (h.curl i z.2)).symm⟩

#print axioms iff_compatible
end DerivativeProbe
end EMKG.Uniform.Torus.Family
