import WaveCombineCalc
import WaveCombineBasic

/-! Isolate the only first derivative of a secondary constraint that
survives subtraction of the shift transport. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields} {u v c : Scalar}


namespace WCalc
private theorem dRaised (κ e : ℝ) (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    dx (fun w => lapse f w * raised κ e f i w) i z =
      ∑ j, (dx (weight f i j) i z * M κ e f j z + weight f i j z * dx (M κ e f j) i z) := by
  have E : (fun w => lapse f w * raised κ e f i w) =
      fun p => ∑ j, weight f i j p * M κ e f j p := by
    funext p
    simp only [raised,weight,mul_sum,mul_assoc]
  have P (j) := (weight_reg hf i j).mul (M_smooth κ e hf j)
  rw [E,Cov.xsum _ P]
  exact sum_congr rfl fun j _ => product_dx (weight_reg hf i j) (M_smooth κ e hf j) i z

theorem normal_lower (hf : RegularFields f) (h : LowerOn f T (H κ e μ f))
    (m : ∀ i, LowerOn f T (M κ e f i)) :
    LowerOn f T (fun z => adv f (H κ e μ f) z - defectH κ e μ f z - drift f (M κ e f) z) := by
  have U (i) : LowerOn f T (raised κ e f i) :=
    LowerOn.sum (w:=fun j z => inv (f.X z) i j * M κ e f j z)
      fun j => LowerOn.mul (Cov.ys hf i j) (m j)
  let R (i : Axis) (z : SpaceTime) := dx (beta f i) i z * H κ e μ f z +
    dx (lapse f) i z * raised κ e f i z + ∑ j, dx (weight f i j) i z * M κ e f j z
  have K (i) : LowerOn f T (R i) :=
    .add (.add (.mul (smooth_dx (beta_smooth hf i) i) h)
      (.mul (smooth_dx (lapse_smooth hf) i) (U i)))
      (LowerOn.sum (w:=fun j z => dx (weight f i j) i z * M κ e f j z)
        fun j => .mul (smooth_dx (weight_reg hf i j) i) (m j))
  apply (LowerOn.sum K).congr
  intro t _ x
  simp only [R,adv,defectH,normalRate,drift,dRaised κ e hf,
    fun i => product_dx (beta_smooth hf i) (H_smooth κ e μ hf),sum_add_distrib]
  ring

theorem tangent_lower (hf : RegularFields f) (h : LowerOn f T (H κ e μ f))
    (m : ∀ i, LowerOn f T (M κ e f i)) (i : Axis) :
    LowerOn f T (fun z => adv f (M κ e f i) z - defectM κ e μ f i z) := by
  let R (j : Axis) (z : SpaceTime) :=
    dx (beta f j) i z * M κ e f j z + dx (beta f j) j z * M κ e f i z
  have K (j) : LowerOn f T (R j) :=
    .add (.mul (smooth_dx (beta_smooth hf j) i) (m j))
      (.mul (smooth_dx (beta_smooth hf j) j) (m i))
  apply ((LowerOn.mul (smooth_dx (lapse_smooth hf) i) h).add (LowerOn.sum K)).congr
  intro t _ x
  simp only [R,adv,defectM,tangentRate,
    fun j => product_dx (beta_smooth hf j) (M_smooth κ e hf i),sum_add_distrib]
  ring
end WCalc
#print axioms WCalc.normal_lower
end EMKG.Full.Geometry.Charged.Jets.ADM
