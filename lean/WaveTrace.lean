import WaveCoefficient
/-! Response of a driver coefficient to an arbitrary physical momentum change. -/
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

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


namespace DriverWave


theorem tr_add_line (X P R : V) (r : ℝ) :
    tr X (P+r • R) = tr X P + r * tr X R := by
  simp only [tr,mix,q_add_line,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  simp only [mul_left_comm r (q X _ _)]

theorem coeff_DP (κ : ℝ) (hf : RegularFields f) (a : Option Axis) (z : SpaceTime)
    (R : V) (hn : N R = 0) (hs : shift R = 0) :
    coeffD κ f a z (0,R,0) =
      if a = none then factor κ (f.X z) * tr (f.X z) R else 0 := by
  have K := homogeneous_line_change (coeff κ a) (jetG f z) (0,R,0)
    ((coeff_smooth κ a (jetG f z) (hf.det z)).differentiableAt (by simp))
  let m := if a = none then factor κ (f.X z) * tr (f.X z) R else 0
  have L (r : ℝ) : coeff κ a (jetG f z + r • (0,R,0)) = coeff κ a (jetG f z) + r * m := by
    have H : N (f.P z+r • R) = N (f.P z) := by
      change N (f.P z) + r * N R = _
      rw [hn,mul_zero,add_zero]
    have B : shift (f.P z+r • R) = shift (f.P z) := by
      funext i
      change shift (f.P z) i + r * shift R i = _
      rw [hs, Pi.zero_apply, mul_zero, add_zero]
    change coeff κ a (f.X z+r • (0:V),f.P z+r • R,spatialD f.X z+r • (0:Axis → V)) = _
    rw [smul_zero,smul_zero,add_zero,add_zero]
    dsimp only [m]
    cases a with
    | none =>
      simp only [coeff,H,tr_add_line,jetG,if_true,factor]
      ring
    | some i =>
      simp only [coeff,B,jetG,Option.some_ne_none,if_false,mul_zero,add_zero]
  simp_rw [L] at K
  exact K.unique (by simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const m).const_add (coeff κ a (jetG f z)))

#print axioms coeff_DP

end DriverWave

end ADM

end EMKG.Full.Geometry.Charged.Jets
