import RateRicci

/-! Initial curvature rate of the electric and magnetic families. Their
longitudinal entry cancels against its trace contribution. Mixed derivatives
of the magnetic off-diagonal entry vanish by transverse independence. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace RicciCalc
theorem axis_second {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (i j : Axis) (z : SpaceTime) :
    dx (dx (fun y => F (y.2 0)) i) j z =
      (if i=0 then (if j=0 then deriv (deriv F) (z.2 0) else 0) else 0) := by
  by_cases e : i = 0
  · have H : dx (fun y => F (y.2 0)) i = fun y => deriv F (y.2 0) := by
      funext y
      simp only [dx,SpatialData.axis_deriv h,e,if_true,mul_one]
    rw [H,if_pos e,dx,SpatialData.axis_deriv (contDiff_infty_iff_deriv.mp h).2]
    split <;> simp
  · have H : dx (fun y => F (y.2 0)) i = fun _ => 0 := by
      funext y
      simp only [dx,SpatialData.axis_deriv h,if_neg e,mul_zero]
    rw [H,if_neg e,derivative_const]

theorem constant_second (c : ℝ) (i j : Axis) (z : SpaceTime) :
    dx (dx (fun _ => c) i) j z = 0 := by
  rw [funext (fun z => derivative_const c z i),derivative_const]
end RicciCalc

open RicciCalc
variable {f : Fields}

theorem magnetic_spatialScalar_rate (d : MagneticData) (κ e μ : ℝ) (hf : RegularFields f)
    (flat : ∀ x : Spatial, q (f.X (0,x)) = 1)
    (vel : ∀ x : Spatial, ∀ i j, dt (fun z => q (f.X z) i j) (0,x) =
       2 * d.secondForm κ e μ (0,x) i j) (x : Spatial) :
    dt (spatialScalar f.X) (0,x) = 0 := by
  have B : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  have K (i j : Axis) : ContDiff ℝ ∞ (fun z => d.secondForm κ e μ z i j) := by
    fin_cases i <;> fin_cases j
    · exact (d.smooth_longitudinal κ e μ).comp B
    · exact (d.smooth_offDiag κ).comp B
    · exact contDiff_const
    · exact (d.smooth_offDiag κ).comp B
    all_goals exact contDiff_const
  rw [flat_spatialScalar_rate hf flat K vel]
  simp (config := {decide := true}) [Fin.sum_univ_three,MagneticData.secondForm,
    MagneticData.shapeMatrix,axis_second (d.smooth_longitudinal κ e μ),
    axis_second (d.smooth_offDiag κ),constant_second]

theorem electric_spatialScalar_rate (d : SpatialData) (κ e μ : ℝ) (hf : RegularFields f)
    (flat : ∀ x : Spatial, q (f.X (0,x)) = 1)
    (vel : ∀ x : Spatial, ∀ i j, dt (fun z => q (f.X z) i j) (0,x) =
       2 * d.secondForm κ e μ (0,x) i j) (x : Spatial) :
    dt (spatialScalar f.X) (0,x) = 0 := by
  have B : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  have K (i j : Axis) : ContDiff ℝ ∞ (fun z => d.secondForm κ e μ z i j) := by
    fin_cases i <;> fin_cases j <;> first | exact (d.smooth_longitudinal κ e μ).comp B | exact contDiff_const
  rw [flat_spatialScalar_rate hf flat K vel]
  simp (config := {decide := true}) [Fin.sum_univ_three,SpatialData.secondForm,
    Gowdy.diag3,axis_second (d.smooth_longitudinal κ e μ),constant_second]

#print axioms magnetic_spatialScalar_rate
#print axioms electric_spatialScalar_rate
end EMKG.Full.Geometry.Charged.Jets.ADM
