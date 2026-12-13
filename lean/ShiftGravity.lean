import NearFlatLimit

/-! The two gravitational stencils commute with grid translations.
Periodic lifting converts a translated polynomial difference to the
corresponding difference of the sampled gravitational observations. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series
open Full.PositiveStep
open GravityEquation (canonical unpack)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem observeG_shift (n : ℕ) (h : ℝ) (i : Axis) (x : Grid n) (u : Grav (Grid n)) :
    observeG (moves n) h (moves n i x) u =
      observeG (moves n) h x (u.1 ∘ moves n i, u.2 ∘ moves n i) := by
  have rev (j : Axis) : (moves n j).symm (moves n i x) = moves n i ((moves n j).symm x) := by
    apply (moves n j).injective
    rw [Equiv.apply_symm_apply, moves_commute n j i, Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;> funext j <;>
    simp only [observeG, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      moves_commute n j i, rev j]

theorem shift_gravity (b : Module.Basis α ℝ State) (s n : ℕ) {m : ℕ}
    (v w : SpaceN α m) (i : Axis)
    (eq : ∀ x, poly b s v x = poly b (s+1) w (x + (spacing n) • (direction i).2) -
      poly b (s+1) w x) (x : Grid n) :
    let T := moves n
    let h := spacing n
    let u := samplePoly b (s+1) n w
    observeG T h (T i x) u.1 - observeG T h x u.1 = observeG T h x (samplePoly b s n v).1 := by
  have per := frozen_periodic _ (poly_periodic b (s+1) w)
  have atSite (y : Grid n) :
      poly b s v (location n y) = poly b (s+1) w (location n (moves n i y)) -
        poly b (s+1) w (location n y) := by
    rw [eq]
    exact congrArg (· - poly b (s+1) w (location n y)) (signed_sites per n 0 i y).1
  let g := (samplePoly b (s+1) n w).1
  have lifted : (samplePoly b s n v).1 = (g.1 ∘ moves n i, g.2 ∘ moves n i) - g := by
    refine Prod.ext ?_ ?_ <;> funext y
    · change (unpack (poly b s v (location n y)).1).1 = _
      rw [atSite, Prod.fst_sub, map_sub]
      rfl
    · change (poly b s v (location n y)).2.1.1 = _
      rw [atSite]
      rfl
  change observeG (moves n) (spacing n) (moves n i x) g - observeG (moves n) (spacing n) x g = _
  rw [lifted, map_sub, observeG_shift]

#print axioms observeG_shift
#print axioms shift_gravity
end EMKG.Uniform.Torus.Family
