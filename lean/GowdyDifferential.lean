import GowdyBase
import GaussTime

noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical
open scoped ContDiff
theorem line_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} (hf : ContDiff ℝ ∞ f) (z v : SpaceTime) :
    HasDerivAt (fun r : ℝ => f (z+r • v)) (fderiv ℝ f z v) 0 :=
  (hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z) (by simp)

theorem smooth_rad : ContDiff ℝ ∞ rad := contDiff_fst.exp
theorem smooth_dt {f : S} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dt f) :=
  field_derivative_smooth hf timeAxis
theorem smooth_dx {f : S} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) :=
  field_derivative_smooth hf (direction 0)
theorem rad_direction (z v : SpaceTime) : fderiv ℝ rad z v = rad z*v.1 := by
  let L := ContinuousLinearMap.fst ℝ ℝ Spatial
  have E := ((Real.hasDerivAt_exp z.1).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  exact (congrArg (fun M : SpaceTime →L[ℝ] ℝ => M v) E).trans (by simp [L,rad,mul_comm])

theorem dt_dx (f : S) (hf : ContDiff ℝ ∞ f) (z : SpaceTime) :
    dt (dx f) z = dx (dt f) z := directional_derivatives_commute hf z (direction 0) timeAxis

namespace Profile
variable {κ : ℝ} (d : Profile κ)
theorem time_timeU (z : SpaceTime) : dt (dt d.u) z =
    (rad z)^2 * dx (dx d.u) z + κ/2*(rad z)^2*(dx d.φ z)^2 := by
  have sp := smooth_dt d.smoothPhi
  have sg := smooth_dx d.smoothPhi
  have dtP := line_derivative sp z timeAxis
  have dtG := line_derivative sg z timeAxis
  have dR := line_derivative smooth_rad z timeAxis
  have dP := line_derivative sp z (direction 0)
  have dG := line_derivative sg z (direction 0)
  have T := (((dtP.pow 2).fun_add ((dR.pow 2).fun_mul (dtG.pow 2))).const_mul (κ/4)).const_add (-1/4)
  have X := ((dP.const_mul (κ/2)).fun_mul dG)
  have sT := line_derivative (smooth_dt d.smoothU) z timeAxis
  have sX := line_derivative (smooth_dx d.smoothU) z (direction 0)
  have et (r : ℝ) := d.timeU (z+r • timeAxis)
  have ex (r : ℝ) := d.spaceU (z+r • direction 0)
  rw [funext et] at sT
  rw [funext ex] at sX
  have ht := sT.unique T
  have hx := sX.unique X
  change dt (dt d.u) z = _ at ht
  change dx (dx d.u) z = _ at hx
  simp only [Pi.pow_apply,zero_smul,add_zero,rad_direction] at ht hx
  change dt (dt d.u) z = _ at ht
  have wave : fderiv ℝ (dt d.φ) z timeAxis = _ := d.wave z
  have comm : fderiv ℝ (dx d.φ) z timeAxis = _ := dt_dx d.φ d.smoothPhi z
  rw [wave,comm] at ht
  rw [ht,hx]
  simp only [timeAxis,mul_one,dt,dx,spatialD]
  ring

theorem inactive_dt {f : S} (hf : ContDiff ℝ ∞ f) (i : Axis)
    (hi : ∀ z, spatialD f z i = 0) (z : SpaceTime) : spatialD (dt f) z i = 0 := by
  rw [show spatialD (dt f) z i = dt (fun y => spatialD f y i) z from
    directional_derivatives_commute hf z timeAxis (direction i)]
  rw [funext hi]; simp [dt]

theorem inactive_dx {f : S} (hf : ContDiff ℝ ∞ f) (i : Axis)
    (hi : ∀ z, spatialD f z i = 0) (z : SpaceTime) : spatialD (dx f) z i = 0 := by
  rw [show spatialD (dx f) z i = dx (fun y => spatialD f y i) z from
    directional_derivatives_commute hf z (direction 0) (direction i)]
  rw [funext hi]; simp [dx,spatialD]
end Profile
end EMKG.Full.Geometry.Gowdy
