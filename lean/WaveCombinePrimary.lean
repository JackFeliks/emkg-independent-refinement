import WaveCombineBasic

/-! The exact driver terms are needed here. Their abstract differential
ideal membership alone would allow derivatives of arbitrarily high order. -/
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
private theorem dFlux (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    dx (driveFlux f i) i z = dx (beta f i) i z * πN f z + beta f i z * dx (πN f) i z -
      ∑ j, (dx (weight f i j) i z * πB f j z + weight f i j z * dx (πB f j) i z) := by
  have E : driveFlux f i = fun p => beta f i p * πN f p -
      ∑ j, weight f i j p * πB f j p := by
    funext p
    have H (j) := metric_inv_symm (f.X p) j i
    simp only [driveFlux,driverY,beta,πN,πB,weight,lapse,H,neg_mul,sum_neg_distrib,
      sub_eq_add_neg]
  have P (j) := (weight_reg hf i j).mul (πB_smooth hf j)
  rw [E,RicciCalc.derivative_sub ((beta_smooth hf i).mul (πN_smooth hf))
    (ContDiff.sum (s:=univ) fun j _ => P j),
    product_dx (beta_smooth hf i) (πN_smooth hf),Cov.xsum _ P]
  exact congrArg (_ - ·) (sum_congr rfl fun j _ => product_dx (weight_reg hf i j) (πB_smooth hf j) i z)

theorem shift_adv (hk : κ ≠ 0) (hf : RegularFields f)
    {z : SpaceTime} (A : timeField f z = flow κ e μ f z) (j : Axis) :
    adv f (πB f j) z = shiftTail f j z - M κ e f j z := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj ⟨j.val+7,by omega⟩
  have U := L.hasFDerivAt.comp z (hf.P.differentiable (by simp) z).hasFDerivAt
  have P : dt (πB f j) z = shift (timeField f z).1.2 j :=
    congrArg (fun D : SpaceTime →L[ℝ] ℝ => D timeAxis) U.fderiv
  rw [adv,P,A,shift_identity hk hf]
  simp only [shiftRemainder,shiftTail,fun i => product_dx (beta_smooth hf i) (πB_smooth hf j),
    sum_add_distrib]
  ring

theorem lapse_adv (hk : κ ≠ 0) (hf : RegularFields f)
    {z : SpaceTime} (A : timeField f z = flow κ e μ f z) :
    adv f (πN f) z = lapseTail κ f z - H κ e μ f z - drift f (πB f) z := by
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 6
  have U := L.hasFDerivAt.comp z (hf.P.differentiable (by simp) z).hasFDerivAt
  have P : dt (πN f) z = N (timeField f z).1.2 :=
    congrArg (fun D : SpaceTime →L[ℝ] ℝ => D timeAxis) U.fderiv
  rw [adv,P,A,lapse_identity hk hf]
  simp only [driveCorrection,dFlux hf,lapseTail,drift,sum_add_distrib,sum_sub_distrib]
  ring

end WCalc
open WCalc

theorem primary_lower (hk : κ ≠ 0) (hf : RegularFields f)
    (A : ∀ t ∈ Icc 0 T, ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x)) :
    LowerOn f T (H κ e μ f) ∧ ∀ i, LowerOn f T (M κ e f i) := by
  constructor
  · have S : Lower f (adv f (πN f)) := .speed none
    apply (((lapse_basic κ hf).val.sub S).sub (drift_lower hf)).slab.congr
    intro t ht x
    rw [lapse_adv hk hf (A t ht x)]
    ring
  · intro i
    have S : Lower f (adv f (πB f i)) := .speed (some i)
    apply ((shift_basic hf i).val.sub S).slab.congr
    intro t ht x
    rw [shift_adv hk hf (A t ht x)]
    ring

#print axioms primary_lower
end EMKG.Full.Geometry.Charged.Jets.ADM
