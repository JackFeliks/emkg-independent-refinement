import RateStressBase
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


theorem matter_line_rate (d : MagneticData) (z : SpaceTime) {X : V} (hx : q X = 1) (W : V) :
    HasDerivAt (fun r : ℝ => flatMatter d z (X+r • W))
      (-(d.energy 2 1 (z.2 0))/2 * (q W).trace - ∑ i, stress d i z * q W i i) 0 := by
  let x := z.2 0
  have V₀ : vol X = 1 := by simp [vol,hx]
  have Q : HasDerivAt (fun r : ℝ => q (X+r • W) 0 0) (q W 0 0) 0 := by
    simp_rw [← affineQ_curve]
    exact (affineQ X W 0 0).tangent
  have A := flat_volume_line hx W
  have I := flat_inv_line hx W
  have F := (((I 0 0).fun_mul (I 1 1)).fun_sub ((I 0 1).fun_mul (I 1 0))).mul_const
    ((deriv d.L x)^2)
  have E := ((Q.mul_const (d.B x^2)).add_const (d.P x^2+(deriv d.B x/2)^2)).fun_div
    (A.const_mul 2) (by simp [V₀])
  have K := ((I 1 1).mul_const (4*d.L x^2)).add_const 1
  simp_rw [flat_matter_expansion]
  apply ((E.fun_add ((A.div_const 2).fun_mul F)).fun_add ((A.div_const 2).fun_mul K)).congr_deriv
  simp (config := {decide := true}) [x,V₀,inv,hx,Matrix.trace,
    Fin.sum_univ_three,stress,MagneticData.energy,SpatialData.energy]
  ring

theorem matter_delta (d : MagneticData) (z : SpaceTime) (W : V) (_hn : N W = 0)
    (_hs : shift W = 0) :
    HasDerivAt (fun r : ℝ => flatMatter d z ((d.fields 1 2 1).X z + r • W))
      (-(d.energy 2 1 (z.2 0))/2 * (q W).trace - ∑ i, stress d i z * q W i i) 0 :=
  matter_line_rate d z (d.metric_value 1 2 1 z) W

#print axioms matter_delta

end ADM

end EMKG.Full.Geometry.Charged.Jets
