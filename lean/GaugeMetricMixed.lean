import GaugeMetricCurrent
import GaugeMetricSymbol

/-! The two crossed smear gradients cancel in the Palatini current. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
variable {X W : SpaceTime → V} {s v : Scalar} {f : Fields}

theorem connLinear_smul (X : SpaceTime → V) (hW : ContDiff ℝ ∞ W) (V : Test v)
    (k i j : Axis) (z : SpaceTime) :
    connLinear X (v • W) k i j z =
      v z * connLinear X W k i j z +
        connSymbol (q (X z))⁻¹ (q (W z)) (spatialD v z) k i j := by
  have H : ContDiff ℝ ∞ (v • W) := V.left.smul hW
  have E (y : SpaceTime) (a b : Axis) : q ((v • W) y) a b = v y * q (W y) a b := by
    change q (v y • W y) a b = _
    simp [q,mul_div_assoc]
  have C (a b) : ContDiff ℝ ∞ (fun w => q (W w) a b) :=
    contDiff_iff_contDiffAt.mpr fun _ => cd_q hW.contDiffAt a b
  have D (a b c) : q (spatialD (v • W) z a) b c =
      spatialD v z a * q (W z) b c + v z * q (spatialD W z a) b c := by
    rw [← metric_spatial _ H]
    simp only [E]
    rw [spatialD_mul V.left (C b c),metric_spatial _ hW]
  simp only [connLinear,connSymbol,D,E,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [inv,mul_assoc (v z),← mul_sum]
  ring

theorem connTrace_smul (X : SpaceTime → V) (hW : ContDiff ℝ ∞ W) (V : Test v)
    (s : Scalar) (z : SpaceTime) :
    (∑ a, spatialD s z a * connTrace X (connLinear X (v • W)) a z) =
    (∑ a, spatialD s z a * (v z * connTrace X (connLinear X W) a z)) +
      crossSymbol (q (X z))⁻¹ (q (W z)) (spatialD s z) (spatialD v z) := by
  simp only [connTrace,crossSymbol,connLinear_smul X hW V,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold inv
  ring

theorem cross_current_cancel (hW : ContDiff ℝ ∞ W) (S : Test s) (V : Test v)
    (f : Fields) (z : SpaceTime) :
    (∑ a, spatialD s z a * connectionCurrent f (connLinear f.X (v • W)) a z) -
    (∑ a, spatialD v z a * connectionCurrent f (connLinear f.X (s • W)) a z) =
    -volume f z * ∑ a, normalCovector s v a z * connTrace f.X (connLinear f.X W) a z := by
  have E (w : Scalar) (D : SpatialConnection) :
      (∑ a, spatialD w z a * connectionCurrent f D a z) =
      volume f z * ∑ a, spatialD w z a * connTrace f.X D a z := by
    simp only [connectionCurrent_eq,mul_sum,mul_left_comm]
  rw [E,E,connTrace_smul _ hW V s,connTrace_smul _ hW S v,
    crossSymbol_symm (q (f.X z))⁻¹ (q (W z)) (spatialD s z) (spatialD v z)
      (metric_inv_symm (f.X z)) (fun i j => congrFun (congrFun (q_symmetric _) j) i),
    ← mul_sub,add_sub_add_right_eq_sub]
  simp only [normalCovector,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

#print axioms cross_current_cancel
end EMKG.Full.Geometry.Charged.Jets.ADM
