import GowdyCurvatureTangent
import GowdyDifferential
import ShearCurvatureIntegral
import RicciDivergence

/-! Integration by parts of the lapse-gradient work in the longitudinal chart.
Each transverse metric variation, lapse and shift is arbitrary and periodic. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 1300000

private def qProj (i j : Axis) : V →L[ℝ] ℝ :=
  (if i=j then 1 else Real.sqrt 2)⁻¹ • EuclideanSpace.proj (index i j)

private theorem qProj_apply (i j : Axis) (H : V) : qProj i j H = q H i j := by
  simp [qProj,q,div_eq_inv_mul]

private def read (a : Axis) : V →L[ℝ] ℝ :=
  ![-(qProj 1 1 + qProj 2 2), 2 • qProj 0 1, 2 • qProj 0 2] a

private theorem read_values (H : V) :
    read 0 H = -(q H 1 1 + q H 2 2) ∧ read 1 H = 2*q H 0 1 ∧ read 2 H = 2*q H 0 2 := by
  simp [read,qProj_apply,two_smul,two_mul]

namespace Profile
variable {κ : ℝ} (d : Profile κ)

private def coeff (z : SpaceTime) := rad z*dx d.u z / κ

private theorem coeff_smooth : ContDiff ℝ ∞ d.coeff :=
  (smooth_rad.mul (smooth_dx d.smoothU)).div_const κ

private theorem coeff_spatial (a : Axis) (z : SpaceTime) :
    spatialD d.coeff z a = rad z/κ * spatialD (dx d.u) z a := by
  have H := ((line_derivative smooth_rad z (direction a)).fun_mul
    (line_derivative (smooth_dx d.smoothU) z (direction a))).div_const κ
  apply (line_derivative d.coeff_smooth z (direction a)).unique
  apply H.congr_deriv
  simp [rad_direction,direction,spatialD]
  ring

def curvatureFlux (H : SpaceTime → V) (a : Axis) (z : SpaceTime) : ℝ := d.coeff z*read a (H z)

def curvatureWork (H : SpaceTime → V) (z : SpaceTime) : ℝ :=
  rad z/κ * dx (dx d.u) z * (q (H z) 1 1 + q (H z) 2 2)

theorem curvatureFlux_smooth {H : SpaceTime → V} (hs : ContDiff ℝ ∞ H) (a : Axis) :
    ContDiff ℝ ∞ (d.curvatureFlux H a) := d.coeff_smooth.mul ((read a).contDiff.comp hs)

theorem curvatureFlux_periodic {H : SpaceTime → V} (hp : FieldPeriodic H) (a : Axis) :
    FieldPeriodic (d.curvatureFlux H a) := by
  intro t x y h
  have hz : dx d.u (t,x) = dx d.u (t,y) :=
    field_derivative_periodic d.smoothU d.periodicU (direction 0) t x y h
  simp only [curvatureFlux,coeff,rad,hz,hp t x y h]

theorem curvature_flux_identity {H : SpaceTime → V} (hs : ContDiff ℝ ∞ H) (z : SpaceTime) :
    rad z * dx d.u z * (2*q (spatialD H z 1) 0 1+2*q (spatialD H z 2) 0 2-
      q (spatialD H z 0) 1 1-q (spatialD H z 0) 2 2)/κ =
      d.curvatureWork H z + ∑ a, spatialD (d.curvatureFlux H a) z a := by
  have grad (a : Axis) : spatialD (d.curvatureFlux H a) z a =
      (rad z/κ * spatialD (dx d.u) z a)*read a (H z) + d.coeff z*read a (spatialD H z a) := by
    change spatialD (fun z => d.coeff z*read a (H z)) z a = _
    rw [Geometry.spatialD_mul (G := fun y => read a (H y)) (d.coeff_smooth) ((read a).contDiff.comp hs), d.coeff_spatial]
    have df := ((read a).hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt).fderiv
    have e : spatialD (fun z => read a (H z)) z a = read a (spatialD H z a) :=
      congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (direction a)) df
    rw [e]
  have zero (i : Axis) (h : i ≠ 0) : spatialD (dx d.u) z i=0 :=
    inactive_dx d.smoothU i (fun v => d.inactiveU v i h) z
  simp only [Fin.sum_univ_three,grad,zero 1 (by decide),zero 2 (by decide),mul_zero,zero_mul,zero_add,
    curvatureWork, (read_values _).1,(read_values _).2.1,(read_values _).2.2,coeff,dx]
  ring

/-- The only surviving work is the transverse trace times the second
spatial derivative of the logarithmic longitudinal length. -/
theorem curvature_work_of_jet (hx : ContDiff ℝ ∞ d.fields.X)
    (jets : ∀ z, spatialD d.fields.X z = jetX (d.m z) (rad z) (dx d.u z))
    (H : SpaceTime → V) (hs : ContDiff ℝ ∞ H) (hp : FieldPeriodic H) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral (fun z => curvature κ (d.fields.X z+r • H z)
      (spatialD (fun y=>d.fields.X y+r • H y) z)) t) (spatialIntegral (d.curvatureWork H) t) 0 := by
  have hm (z : SpaceTime) : 0 < d.m z := Real.exp_pos _
  have hr (z : SpaceTime) : 0 < rad z := Real.exp_pos _
  have hd (x : Spatial) : 0 < (q (d.fields.X (t,x))).det := by
    change 0 < (q (config (d.m (t,x)) (rad (t,x)))).det
    rw [det_config]; exact sq_pos_of_pos (mul_pos (hm _) (hr _))
  have report : Continuous (d.curvatureWork H) :=
    (((smooth_rad.div_const κ).mul (smooth_dx (smooth_dx d.smoothU))).mul
      (((qProj 1 1).contDiff.comp hs).add ((qProj 2 2).contDiff.comp hs))).continuous.congr
        (fun z => by simp [curvatureWork,qProj_apply])
  have V := spatialIntegral_add_divergence report (d.curvatureFlux H) (d.curvatureFlux_smooth hs) (d.curvatureFlux_periodic hp) t
  refine (Shear.integrated_curvature_derivative κ d.fields.X H hx hs t hd _ ?_).congr_deriv V
  intro x
  rw [← d.curvature_flux_identity hs (t,x),jets]
  exact curvature_tangent κ _ _ _ (hm _) (hr _) _ _

end Profile
end EMKG.Full.Geometry.Gowdy
