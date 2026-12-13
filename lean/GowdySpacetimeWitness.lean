import GowdySpacetime
import GowdyProfiles

/-! Pointwise geometric curvature and scalar matter witnesses. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Spacetime
open Subsidiary Real
open scoped Matrix ContDiff Real
variable {κ : ℝ} (d : Profile κ)

theorem orbit_curvature_positive (p : SpaceTime) :
    0 < curvatureForm (christoffel d) yI zI p yI zI := by
  rw [show curvatureForm (christoffel d) yI zI p yI zI =
      1/(4*rad p*(d.m p)^2) from orbit_curvature (frame d) p]
  exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sq_pos_of_pos (Real.exp_pos _)))

theorem ricci_time (p : SpaceTime) : covariantRicci (christoffel d) p tI tI = κ/2*(dt d.φ p)^2 := by
  rw [ricci_scalar,time_coordinate d.smoothPhi]
  ring

theorem ricci_space (p : SpaceTime) : covariantRicci (christoffel d) p xI xI = κ/2*(dx d.φ p)^2 := by
  rw [ricci_scalar,show Subsidiary.coordD xI d.φ = dx d.φ from space_coordinate d.smoothPhi _]
  ring

/-- Minus the mixed time-time stress agrees with the scalar energy density
in the future unit normal frame, since the shift vanishes. -/
theorem scalar_energy (e : ℝ) (p : SpaceTime) :
    -(totalStress e 0 (inverse d) 0 d.φ 0 tI tI p) =
      ((dt d.φ p/(d.m p*rad p))^2 + (dx d.φ p/d.m p)^2)/2 := by
  rw [real_massless_stress,oneStress_eq]
  simp (config := {decide := true}) [raiseOne,inverse,inverse4,diagTable,scalar_components,
    Fintype.sum_option]
  field_simp [show rad p≠0 from (Real.exp_pos _).ne',show d.m p≠0 from (Real.exp_pos _).ne']
  ring

theorem mode_initial_ricci (f₀ f₁ U₀ : ℝ) (x : Spatial) :
    let d := modeProfile κ f₀ f₁ U₀
    covariantRicci (christoffel d) (0,x) tI tI = κ/2*(f₁*cos (x 0))^2 ∧
    covariantRicci (christoffel d) (0,x) xI xI = κ/2*(f₀*sin (x 0))^2 := by
  intro d
  constructor
  · rw [ricci_time,(modeProfile_initial κ f₀ f₁ U₀ x).2.1]
  · rw [ricci_space]
    change κ/2*(dx (mode f₀ f₁).phiMode (0,x))^2 = _
    rw [(mode f₀ f₁).phi_space]
    change κ/2*((mode f₀ f₁).f 0*(-sin (x 0)))^2 = _
    rw [(mode f₀ f₁).initial]
    ring

#print axioms mode_initial_ricci
#print axioms orbit_curvature_positive
#print axioms scalar_energy
end EMKG.Full.Geometry.Gowdy.Spacetime
