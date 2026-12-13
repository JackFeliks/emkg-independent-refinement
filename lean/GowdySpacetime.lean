import GowdySpacetimeRicci
import GowdySpacetimeMatter
import GowdySpacetimeFrame

/-! The areal harmonic coordinates solve the four-dimensional coupled field
equations for each smooth profile constructed from the reduced data. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1500000
local notation "D[" a "]" => Subsidiary.coordD a

variable {κ : ℝ} (d : Profile κ)
/-- Covariant trace-reversed Einstein equations in all sixteen components. -/
theorem ricci_scalar (p : SpaceTime) (i j : Ix) :
    covariantRicci (christoffel d) p i j = κ/2 * D[i] d.φ p * D[j] d.φ p := by
  have H := ricci_formula (frame d) (frame_cross d) (frame_inactive d) p i j
  change covariantRicci (christoffel d) p i j = ricciTable (rad p) (dt d.u p) (dx d.u p)
    (D[tI] (dt d.u) p) (D[xI] (dx d.u) p) i j at H
  rw [H,time_coordinate (smooth_dt d.smoothU),space_coordinate (smooth_dx d.smoothU)]
  change ricciTable (rad p) (dt d.u p) (dx d.u p) (dt (dt d.u) p) (dx (dx d.u) p) i j = _
  rw [d.time_timeU,d.timeU,d.spaceU,scalar_components d p i,scalar_components d p j]
  clear H
  revert i j
  apply index_four <;> apply index_four <;> simp (config := {decide := true}) [ricciTable]
  all_goals field_simp [show rad p≠0 from (Real.exp_pos _).ne']
  all_goals ring

theorem harmonic_coordinates (a : Ix) (p : SpaceTime) :
    (∑ i, ∑ j, inverse d p i j * christoffel d i p a j) = 0 := harmonic (frame d) a p

theorem wave_contraction (p : SpaceTime) :
    (∑ i, ∑ j, inverse d p i j * D[i] (D[j] d.φ) p)=0 := by
  have O (i : Axis) (h : i≠0) : D[some i] d.φ=0 := by
    rw [space_coordinate d.smoothPhi]
    exact funext (fun z => d.inactivePhi z i h)
  have y := O 1 (by decide)
  have z := O 2 (by decide)
  have ex : D[xI] d.φ = dx d.φ := space_coordinate d.smoothPhi _
  have sxx : D[xI] (dx d.φ) = dx (dx d.φ) := space_coordinate (smooth_dx d.smoothPhi) _
  have zero (a : Ix) : D[a] (0 : SF) p=0 := (partial_const _ _ 0).value
  simp (config := {decide := true}) [inverse,inverse4,diagTable,Fintype.sum_option,Fin.sum_univ_three,
    y,z,zero,
    time_coordinate d.smoothPhi,time_coordinate (smooth_dt d.smoothPhi),ex,sxx,d.wave]
  field_simp [show rad p≠0 from (Real.exp_pos _).ne',show d.m p≠0 from (Real.exp_pos _).ne']
  ring

theorem field_equations (e : ℝ) (p : SpaceTime) :
    (∀ a b, einsteinOf (geometry d) (inverse d) a b p = κ/2 * totalStress e 0 (inverse d) 0 d.φ 0 a b p) ∧
    (∀ j, maxwellSource (christoffel d) (inverse d) (faraday 0) j p = scalarCurrent e (inverse d) 0 d.φ 0 j p) ∧
    ChargedKGAt e 0 (christoffel d) (inverse d) 0 d.φ 0 p :=
  ⟨fun i j => real_einstein κ e d.φ (inverse_symmetric (frame d)) (ricci_scalar d) i j p,
    fun j => real_maxwell e _ _ d.φ j p,real_kg e d.φ p (fun a => harmonic_coordinates d a p) (wave_contraction d p)⟩

theorem curved_of_gradient (hκ : κ ≠ 0) {p : SpaceTime} {i : Ix} (h : D[i] d.φ p≠0) :
    covariantRicci (christoffel d) p i i ≠ 0 := by
  rw [ricci_scalar]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hκ (by norm_num)) h) h

#print axioms field_equations
#print axioms curved_of_gradient
end EMKG.Full.Geometry.Gowdy.Spacetime
