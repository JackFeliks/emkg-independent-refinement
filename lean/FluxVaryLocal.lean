import FluxVaryBase
import FluxStressSpace

/-! Quadratic electric and magnetic slopes at fixed canonical matter.
The two inverse metric factors in the magnetic energy give equal
contributions by antisymmetry of the ordered curl. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

namespace Maxwell
open Finset

def magBlock (f : Fields) (i j : Axis) (z : SpaceTime) :=
  ∑ k, ∑ l, inv (f.X z) k l * normalMagnetic f z i k * normalMagnetic f z j l

def elSlope (f : Fields) (S : Mat) (z : SpaceTime) :=
  ∑ i, ∑ j, normalLowerE f z i * normalLowerE f z j * S i j

def magSlope (f : Fields) (S : Mat) (z : SpaceTime) :=
  ∑ i, ∑ j, magBlock f i j z * S i j

theorem magBlock_symm (f : Fields) (i j : Axis) (z : SpaceTime) :
    magBlock f i j z = magBlock f j i z := by
  unfold magBlock
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [metric_inv_symm (f.X z) l k]
  ring

variable {z : SpaceTime} {W : SpaceTime → V} {S : Mat}

theorem electric_slope (hq : q (W z) = q (f.X z) * S * q (f.X z)) :
    HasDerivAt (fun r : ℝ => electricSq (metricVariation f W r) z) (elSlope f S z) 0 := by
  have K := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun j _ =>
      ((vary_q (f.X z) (W z) i j).mul_const (f.E i z)).mul_const (f.E j z)
  apply K.congr_deriv
  have C (i : Axis) :
      (∑ j, q (W z) i j * f.E i z * f.E j z) =
      ∑ k, (q (f.X z) * S) i k * f.E i z * normalLowerE f z k := by
    rw [hq]
    simp only [Matrix.mul_apply,sum_mul,mul_sum,normalLowerE]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [C]
  rw [sum_comm]
  unfold elSlope
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold normalLowerE
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [show q (f.X z) j i = q (f.X z) i j from
    congrArg (fun M => M i j) (q_symmetric (f.X z))]
  ring

private theorem magnetic_pair (f : Fields) (z : SpaceTime) (S : Mat) :
    (∑ i, ∑ j, ∑ k, ∑ l, (-S i k * inv (f.X z) j l + inv (f.X z) i k * -S j l) *
        normalMagnetic f z i j * normalMagnetic f z k l) = -2 * magSlope f S z := by
  let T (i j k l : Axis) := -S i k * inv (f.X z) j l *
    normalMagnetic f z i j * normalMagnetic f z k l
  have B (i j k l : Axis) : inv (f.X z) i k * -S j l *
      normalMagnetic f z i j * normalMagnetic f z k l = T j i l k := by
    simp only [T,normalMagnetic]
    ring
  have C : (∑ i, ∑ j, ∑ k, ∑ l, T j i l k) = ∑ i, ∑ j, ∑ k, ∑ l, T i j k l := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
  have D : (∑ i, ∑ j, ∑ k, ∑ l, T i j k l) = -magSlope f S z := by
    simp only [magSlope,magBlock,sum_mul,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    unfold T
    ring
  simp only [add_mul,sum_add_distrib,B]
  change (∑ i, ∑ j, ∑ k, ∑ l, T i j k l) + (∑ i, ∑ j, ∑ k, ∑ l, T j i l k) = _
  rw [C,D]
  ring

theorem magnetic_slope (hf : RegularFields f) (hq : q (W z) = q (f.X z) * S * q (f.X z)) :
    HasDerivAt (fun r : ℝ => magneticSq (metricVariation f W r) z) (-2 * magSlope f S z) 0 := by
  have H := vary_inv (hf.det z) hq
  have K := HasDerivAt.fun_sum (u:=univ) fun i _ =>
    HasDerivAt.fun_sum (u:=univ) fun j _ =>
      HasDerivAt.fun_sum (u:=univ) fun k _ =>
        HasDerivAt.fun_sum (u:=univ) fun l _ =>
          (((H i k).fun_mul (H j l)).mul_const (normalMagnetic f z i j)).mul_const
            (normalMagnetic f z k l)
  apply K.congr_deriv
  simp only [zero_smul,add_zero]
  exact magnetic_pair _ _ _

#print axioms magnetic_slope
#print axioms electric_slope
end Maxwell
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
