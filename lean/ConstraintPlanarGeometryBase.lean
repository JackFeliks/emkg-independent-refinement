import ConstraintBase

/-! Plane-symmetric spatial metrics in logarithmic derivative variables.
No relation between the time derivatives of these fields is required. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Gowdy
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

structure MetricData (X : SpaceTime → V) (a R u d : S) : Prop where
  metric : ∀ z, q (X z) = diag3 (a z) (R z) (R z)
  posA : ∀ z, 0 < a z
  posR : ∀ z, 0 < R z
  smoothA : ContDiff ℝ ∞ a
  smoothR : ContDiff ℝ ∞ R
  smoothU : ContDiff ℝ ∞ u
  smoothD : ContDiff ℝ ∞ d
  derivA : ∀ z, spatialD a z 0 = 2*a z*u z
  derivR : ∀ z, spatialD R z 0 = R z*d z
  transA : ∀ z i, i ≠ 0 → spatialD a z i = 0
  transR : ∀ z i, i ≠ 0 → spatialD R z i = 0
  transD : ∀ z i, i ≠ 0 → spatialD d z i = 0

def planeConnection (u b c : S) : SpatialConnection := fun k i j =>
  ![![![u,0,0],![0,b,0],![0,0,b]],
    ![![0,c,0],![c,0,0],![0,0,0]],
    ![![0,0,c],![0,0,0],![c,0,0]]] k i j

namespace MetricData
variable {X : SpaceTime → V} {a R u d : S} (h : MetricData X a R u d)
include h

theorem inverse (z : SpaceTime) :
    (q (X z))⁻¹ = diag3 (a z)⁻¹ (R z)⁻¹ (R z)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [h.metric,diag3,diag3,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [(h.posA z).ne',(h.posR z).ne']

theorem volume (z : SpaceTime) : vol (X z) = Real.sqrt (a z) * R z := by
  simp only [vol,h.metric,diag3,Matrix.det_diagonal,Fin.prod_univ_three]
  change Real.sqrt (a z * R z * R z) = _
  rw [mul_assoc,← sq,Real.sqrt_mul (h.posA z).le,Real.sqrt_sq (h.posR z).le]

theorem volume_sq (z : SpaceTime) : vol (X z)^2 = a z * R z^2 := by
  rw [h.volume,mul_pow,Real.sq_sqrt (h.posA z).le]

theorem volume_pos (z : SpaceTime) : 0 < vol (X z) := by
  rw [h.volume]
  exact mul_pos (Real.sqrt_pos.mpr (h.posA z)) (h.posR z)

theorem volume_smooth : ContDiff ℝ ∞ (fun z => vol (X z)) := by
  simp_rw [h.volume]
  exact (h.smoothA.sqrt (fun z => (h.posA z).ne')).mul h.smoothR

private theorem volume_rule (z : SpaceTime) (i : Axis) :
    2 * vol (X z) * spatialD (fun y => vol (X y)) z i =
      spatialD a z i * (R z)^2 + 2 * a z * R z * spatialD R z i := by
  have E : (fun y => vol (X y)*vol (X y)) = (fun y => a y*(R y*R y)) := by
    funext y
    simpa only [sq] using h.volume_sq y
  have H := congrArg (fun F => spatialD F z i) E
  rw [spatialD_mul h.volume_smooth h.volume_smooth,
    spatialD_mul h.smoothA (h.smoothR.mul h.smoothR),spatialD_mul h.smoothR h.smoothR] at H
  linear_combination H

theorem volume_deriv (z : SpaceTime) :
    spatialD (fun y => vol (X y)) z 0 = vol (X z) * (u z + d z) := by
  have H := h.volume_rule z 0
  rw [h.derivA,h.derivR] at H
  apply mul_left_cancel₀ (mul_ne_zero (show (2:ℝ) ≠ 0 by norm_num) (h.volume_pos z).ne')
  linear_combination H - 2*(u z+d z)*(h.volume_sq z)

theorem volume_trans (z : SpaceTime) (i : Axis) (hi : i ≠ 0) :
    spatialD (fun y => vol (X y)) z i = 0 := by
  have H := h.volume_rule z i
  rw [h.transA z i hi,h.transR z i hi,zero_mul,mul_zero,add_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (by norm_num) (h.volume_pos z).ne')

end MetricData
end EMKG.Full.Geometry.Charged.Jets.Planar
