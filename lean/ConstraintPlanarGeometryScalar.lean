import ConstraintPlanarGeometryConnection

/-! Actual spatial Ricci contraction in the plane-symmetric sector. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Gowdy
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem scalar_connection (x y : ℝ) (u b c : S) (z : SpaceTime) :
    (∑ i, ∑ j, diag3 x y y i j * spatialRicci (planeConnection u b c) i j z) =
      x*(-2*spatialD c z 0 + 2*u z*c z - 2*(c z)^2) + 2*y*(spatialD b z 0 + b z*u z) := by
  simp (config := {decide := true}) [Fin.sum_univ_three,diag3,spatialRicci,ricciProduct,
    planeConnection,spatial_zero]
  ring

namespace MetricData
variable {X : SpaceTime → V} {a R u d : S} (h : MetricData X a R u d)
include h

theorem scalar (z : SpaceTime) :
    spatialScalar X z =
      -(2 * spatialD d z 0 + 3/2*(d z)^2 - 2*u z*d z) / a z := by
  have ha := (h.posA z).ne'
  have hr := (h.posR z).ne'
  have hRD := h.smoothR.mul h.smoothD
  have hQ := hRD.div h.smoothA (fun y => (h.posA y).ne')
  simp only [spatialScalar,inv,h.inverse,h.connection]
  rw [scalar_connection,spatial_half h.smoothD,spatial_half hQ.neg,spatial_negative hQ,
    spatial_quotient hRD h.smoothA (fun y => (h.posA y).ne'),
    spatialD_mul h.smoothR h.smoothD,h.derivA,h.derivR]
  field_simp
  ring

#print axioms scalar
end MetricData
end EMKG.Full.Geometry.Charged.Jets.Planar
