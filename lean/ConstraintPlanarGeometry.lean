import ConstraintPlanarGeometryScalar

/-! Spatial divergence of the trace-adjusted extrinsic curvature. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Physical Gowdy
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem divergence_connection (X : SpaceTime → V) (k : SpaceTime → Mat)
    (u b c x y : S) (hG : spatialLeviCivita X = planeConnection u b c)
    (hmix : ∀ z, let B := (q (X z))⁻¹ * k z
      B - B.trace • (1 : Mat) = diag3 (x z) (y z) (y z))
    (j : Axis) (z : SpaceTime) :
    GaugeExample.vacuumMomentum X k j z =
      if j = 0 then spatialD x z 0 + 2*c z*(x z-y z) else spatialD y z j := by
  simp only [GaugeExample.vacuumMomentum,hG,hmix]
  fin_cases j <;> simp (config := {decide := true})
    [Fin.sum_univ_three,diag3,planeConnection,spatial_constant]
  ring

private theorem diag_mixed (l w v : ℝ) :
    let B := (1/v) • diag3 l (w/2) (w/2)
    B - B.trace • (1 : Mat) = diag3 ((-w)/v) ((-l-w/2)/v) ((-l-w/2)/v) := by
  simp only [Matrix.trace_smul,diag3_trace,smul_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3,Matrix.sub_apply] <;> ring

namespace MetricData
variable {X : SpaceTime → V} {a R u d : S} (h : MetricData X a R u d)
include h

theorem momentum (k : SpaceTime → Mat) (l w : S)
    (hl : ContDiff ℝ ∞ l) (hw : ContDiff ℝ ∞ w)
    (tl : ∀ z i, i ≠ 0 → spatialD l z i = 0) (tw : ∀ z i, i ≠ 0 → spatialD w z i = 0)
    (mix : ∀ z, (q (X z))⁻¹ * k z = (1/vol (X z)) • diag3 (l z) (w z/2) (w z/2))
    (j : Axis) (z : SpaceTime) :
    GaugeExample.vacuumMomentum X k j z =
      if j = 0 then (-spatialD w z 0 + w z*u z+d z*l z+w z*d z/2)/vol (X z) else 0 := by
  have hv := h.volume_smooth
  have hn := fun z => (h.volume_pos z).ne'
  have nz := hn z
  rw [divergence_connection X k _ _ _ (fun z => (-w z)/vol (X z))
    (fun z => (-l z-w z/2)/vol (X z)) h.connection (by intro y; simp only [mix,diag_mixed])]
  by_cases hj : j = 0
  · rw [if_pos hj,if_pos hj,spatial_quotient hw.neg hv hn,spatial_negative hw,h.volume_deriv]
    field_simp
    ring
  · rw [if_neg hj,if_neg hj,spatial_quotient (hl.neg.sub (hw.div_const 2)) hv hn,
      spatial_minus hl.neg (hw.div_const 2),spatial_negative hl,spatial_half hw,tl z j hj,
      tw z j hj,h.volume_trans z j hj]
    ring

theorem shape_eq (k : SpaceTime → Mat) (l w : S)
    (mix : ∀ z, (q (X z))⁻¹ * k z = (1/vol (X z)) • diag3 (l z) (w z/2) (w z/2))
    (z : SpaceTime) :
    shape (X z) (k z) =
      diag3 (l z / vol (X z)) (w z/(2*vol (X z))) (w z/(2*vol (X z))) := by
  have ha := (h.posA z).ne'
  have hr := (h.posR z).ne'
  have hv := (h.volume_pos z).ne'
  have L : q (X z) * (q (X z))⁻¹ = 1 := by
    rw [h.inverse,h.metric,diag3_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag3,ha,hr]
  calc
    _ = q (X z) * ((q (X z))⁻¹ * k z) * (q (X z))⁻¹ := by
      rw [← Matrix.mul_assoc,L,Matrix.one_mul]
      rfl
    _ = _ := by
      rw [mix,h.inverse,h.metric,Matrix.mul_smul,Matrix.smul_mul,diag3_mul,diag3_mul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diag3] <;> field_simp

#print axioms shape_eq
#print axioms momentum
end MetricData
end EMKG.Full.Geometry.Charged.Jets.Planar
