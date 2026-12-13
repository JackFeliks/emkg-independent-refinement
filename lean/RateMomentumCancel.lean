import RateMomentumStress

/-! Spatial derivative cancellation between the metric and matter forces.
The longitudinal electric field, transverse potential and real scalar
momentum are free smooth periodic functions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace RateM

def diagonal (d : MagneticData) (i : Axis) (x : ℝ) :=
  if i = 0 then -((d.B x)^2+4*(d.L x)^2+1)/2
  else if i = 1 then -(1:ℝ)/2
  else -((deriv d.L x)^2+4*(d.L x)^2+1)/2

theorem diagonal_smooth (d : MagneticData) (i : Axis) : ContDiff ℝ ∞ (diagonal d i) := by
  have B := d.smoothB
  have L := d.smoothL
  have D := (contDiff_infty_iff_deriv.mp d.smoothL).2
  unfold diagonal
  split_ifs <;> fun_prop

theorem energy_smooth (d : MagneticData) : ContDiff ℝ ∞ (d.energy 2 1) := by
  have B := d.smoothB
  have L := d.smoothL
  have P := d.smoothP
  have D := (contDiff_infty_iff_deriv.mp d.smoothL).2
  have E := (contDiff_infty_iff_deriv.mp d.smoothB).2
  unfold MagneticData.energy SpatialData.energy
  fun_prop

theorem longitudinal_identity (d : MagneticData) (x : ℝ) :
    deriv (d.energy 2 1) x + 2 * deriv (diagonal d 0) x =
      (deriv (deriv d.L) x-4*d.L x)*deriv d.L x + d.P x*deriv d.P x +
      deriv d.B x*deriv (deriv d.B) x/4 - d.B x*deriv d.B x := by
  have B := (d.smoothB.differentiable (by simp) x).hasDerivAt
  have L := (d.smoothL.differentiable (by simp) x).hasDerivAt
  have P := (d.smoothP.differentiable (by simp) x).hasDerivAt
  have D := ((contDiff_infty_iff_deriv.mp d.smoothL).2.differentiable (by simp) x).hasDerivAt
  have E := ((contDiff_infty_iff_deriv.mp d.smoothB).2.differentiable (by simp) x).hasDerivAt
  have A := (((((B.fun_pow 2).fun_add (P.fun_pow 2)).fun_add
    ((E.neg.div_const 2).fun_pow 2)).add_const ((1:ℝ)^2)).div_const 2).fun_add
      (((D.fun_pow 2).fun_add ((L.const_mul 2).fun_pow 2)).div_const 2)
  have C := ((((B.fun_pow 2).fun_add ((L.fun_pow 2).const_mul 4)).add_const 1).neg.div_const 2)
  have a : deriv (d.energy 2 1) x = _ := A.deriv
  have c : deriv (diagonal d 0) x = _ := C.deriv
  rw [a,c]
  norm_num
  ring

end RateM
open RateM

theorem stress_cancel (d : MagneticData) (i : Axis) (x : Spatial) :
    -dx (fun z => d.energy 2 1 (z.2 0)) i (0,x) - 2*dx (stress d i) i (0,x) +
      (if i=0 then (deriv (deriv d.L) (x 0)-4*d.L (x 0))*deriv d.L (x 0) +
        d.P (x 0)*deriv d.P (x 0) + deriv d.B (x 0)*deriv (deriv d.B) (x 0)/4 -
        d.B (x 0)*deriv d.B (x 0) else 0) = 0 := by
  have h : stress d i = fun z => diagonal d i (z.2 0) := rfl
  rw [dx,dx,h,SpatialData.axis_deriv (energy_smooth d),
      SpatialData.axis_deriv (diagonal_smooth d i)]
  by_cases hi : i=0
  · subst i
    simp only [if_true,mul_one]
    linear_combination -(longitudinal_identity d (x 0))
  · simp [hi]

#print axioms stress_cancel
end EMKG.Full.Geometry.Charged.Jets.ADM
