import ConstraintPlanarGeometryBase

/-! Direct coordinate calculation of the spatial Levi-Civita connection. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Gowdy
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem spatial_quotient {f g : S} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hn : ∀ z, g z ≠ 0) (z : SpaceTime) (i : Axis) :
    spatialD (fun y => f y / g y) z i =
      (spatialD f z i * g z - f z * spatialD g z i) / (g z)^2 := by
  apply (line_derivative (hf.div hg hn) z (direction i)).unique
  have H := (line_derivative hf z (direction i)).div (line_derivative hg z (direction i))
    (by simpa using hn z)
  simp only [zero_smul,add_zero] at H
  exact H

theorem spatial_constant (b : ℝ) (z : SpaceTime) (i : Axis) :
    spatialD (fun _ => b) z i = 0 := by simp [spatialD]

theorem spatial_zero (z : SpaceTime) (i : Axis) : spatialD (0 : S) z i = 0 :=
  spatial_constant 0 z i

theorem spatial_negative {f : S} (hf : ContDiff ℝ ∞ f) (z : SpaceTime) (i : Axis) :
    spatialD (fun y => -f y) z i = -spatialD f z i :=
  (line_derivative hf.neg z (direction i)).unique (line_derivative hf z (direction i)).neg

theorem spatial_minus {f g : S} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : SpaceTime) (i : Axis) :
    spatialD (fun y => f y - g y) z i = spatialD f z i - spatialD g z i :=
  (line_derivative (hf.sub hg) z (direction i)).unique
    ((line_derivative hf z (direction i)).sub (line_derivative hg z (direction i)))

theorem spatial_half {f : S} (hf : ContDiff ℝ ∞ f) (z : SpaceTime) (i : Axis) :
    spatialD (fun y => f y/2) z i = spatialD f z i / 2 :=
  (line_derivative (hf.div_const 2) z (direction i)).unique
    ((line_derivative hf z (direction i)).div_const 2)

namespace MetricData
variable {X : SpaceTime → V} {a R u d : S} (h : MetricData X a R u d)
include h

theorem connection :
    spatialLeviCivita X = planeConnection u (fun z => -(R z*d z/a z)/2) (fun z => d z/2) := by
  funext k i j z
  have a1 := h.transA z 1 (by decide)
  have a2 := h.transA z 2 (by decide)
  have r1 := h.transR z 1 (by decide)
  have r2 := h.transR z 2 (by decide)
  have ha := (h.posA z).ne'
  have hr := (h.posR z).ne'
  simp only [spatialLeviCivita,inv,h.inverse,Fin.sum_univ_three]
  simp only [h.metric]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [planeConnection,diag3,spatial_constant,
      a1,a2,r1,r2,h.derivA,h.derivR] <;> field_simp

end MetricData
end EMKG.Full.Geometry.Charged.Jets.Planar
