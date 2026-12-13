import PhysicalTangentSlice
import SmoothSlice

/-! Every compatible smooth spatial trial is tangent to the physical
derivative identities under the full, unprojected first-order vector
field. This calculation requires no continuum trajectory. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem frozen_fields_regular (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) : RegularFields (fields (freeze u)) :=
  fields_regular _ (hu.comp contDiff_snd) (fun z => (hp z.2).det_pos) (fun z => hn z.2)

theorem freeze_rhs (κ e m : ℝ) (u : Spatial → State) (hu : ContDiff ℝ ∞ u) :
    freeze (spatialRhs κ e m u) = GravityEquation.rhs κ e m (freeze u) := by
  funext z
  unfold freeze
  simp only [spatialRhs, GravityEquation.rhs, spatialD_freeze u (hu.differentiable (by simp))]

theorem rhs_rate (κ e m : ℝ) (hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) (h : Compatible (freeze u)) :
    freeze (spatialRhs κ e m u) =
      coupledRate (euler (continuumFlux κ e m (fields (freeze u)))) := by
  rw [freeze_rhs κ e m u hu]
  funext z
  have eq := canonical_rhs κ e m (fields (freeze u)) (frozen_fields_regular u hu hp hn)
    z hκ (hp z.2)
  rw [state_fields _ h] at eq
  exact eq

theorem rhs_state (κ e m : ℝ) (hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) (h : Compatible (freeze u)) :
    freeze (spatialRhs κ e m u) =
      state (asFields (euler (continuumFlux κ e m (fields (freeze u))))) :=
  rhs_rate κ e m hκ u hu hp hn h

theorem rhs_compatible (κ e m : ℝ) (hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) (h : Compatible (freeze u)) :
    Compatible (freeze (spatialRhs κ e m u)) := by
  rw [rhs_state κ e m hκ u hu hp hn h]
  exact compatible_state _

theorem rhs_canonical (κ e m : ℝ) (hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) (h : Compatible (freeze u)) (z : SpaceTime) :
    canonical (spatialRhs κ e m u z.2) =
      euler (continuumFlux κ e m (fields (freeze u))) z := by
  change canonical (freeze (spatialRhs κ e m u) z) = _
  rw [rhs_rate κ e m hκ u hu hp hn h, canonical_rate]

#print axioms frozen_fields_regular
#print axioms freeze_rhs
#print axioms rhs_rate
#print axioms rhs_state
#print axioms rhs_compatible
#print axioms rhs_canonical
end EMKG.Uniform.Torus.Family
