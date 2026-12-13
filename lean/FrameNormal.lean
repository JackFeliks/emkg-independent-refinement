import FrameTransport

/-! The evolution contribution to the spatial Ricci tensor. The time
derivative of the lapse cancels by metric compatibility, leaving its
spatial Hessian and the Lie derivative of the second form. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}
open Subsidiary
variable {κ e μ : ℝ} {z : SpaceTime}


theorem acceleration_smooth (hf : RegularFields f) (i : Axis) :
    ContDiff ℝ ∞ (normalChange f none i) :=
  (lc_smooth hf (some i) none none).sub (ContDiff.sum (s:=Finset.univ) fun b _ =>
    (beta_smooth hf b).mul (entry_smooth hf none i b))

theorem acceleration_dx (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    dx (dx (lapse f) i) j z = dx (lapse f) j z * normalChange f none i z +
      lapse f z * dx (normalChange f none i) j z := by
  have E : dx (lapse f) i = fun w => lapse f w * normalChange f none i w :=
    funext fun _ => (normal_change_time hf i _).symm
  rw [E,product_dx (lapse_smooth hf) (acceleration_smooth hf i)]

theorem normal_dot (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    lapse f z * (∑ a, normalCoeff f a z * LC f (some j) z a (some i)) =
    adv f (lapse f) z * lcEntry f none j i z +
      ∑ b, dx (lapse f) b z * intrinsic f b j i z := by
  have E (b : Axis) : lapse f z * normalCoeff f (some b) z = dx (lapse f) b z :=
    normal_change_time hf b z
  have H (b : Axis) :
      dx (lapse f) b z * LC f (some j) z (some b) (some i) =
      dx (lapse f) b z * intrinsic f b j i z -
        beta f b z * dx (lapse f) b z * lcEntry f none j i z := by
    rw [entry_space hf]
    unfold lcEntry
    ring
  rw [Fintype.sum_option,mul_add,← mul_assoc,normal_coeff_dt hf,mul_sum]
  simp only [← mul_assoc,E,H,sum_sub_distrib,← sum_mul,adv,lcEntry]
  ring

theorem normal_dot' (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    lapse f z * (∑ a, LC f (some j) z none a * normalChange f a i z) =
    dx (lapse f) j z * normalChange f none i z +
      ∑ b, secondForm f j b z * (dx (beta f b) i z + lapse f z * raisedSecond f b i z) := by
  have H (b : Axis) :
      secondForm f j b z * (dx (beta f b) i z + lapse f z * raisedSecond f b i z) =
      lapse f z * (LC f (some j) z none (some b) * normalChange f (some b) i z) +
        lapse f z * (beta f b z * lcEntry f none j b z) * normalChange f none i z := by
    have D : lapse f z * raisedSecond f b i z =
        normalChange f (some b) i z + beta f b z * normalChange f none i z -
        dx (beta f b) i z := (normal_change_space hf b i z).symm
    rw [D,secondForm,lcEntry]
    ring
  rw [Fintype.sum_option,← normal_change_time hf j]
  simp only [H,sum_add_distrib,← sum_mul,← mul_sum]
  unfold normalChange
  ring

theorem normal_geometric (hf : RegularFields f) (i j : Axis) (z : SpaceTime) :
    lapse f z * normalRect f i j z =
    adv f (secondForm f j i) z - (∑ b, dx (beta f b) j z * secondForm f b i z) -
      (∑ b, secondForm f j b z * (dx (beta f b) i z + lapse f z * raisedSecond f b i z)) -
      Cov.hess f (lapse f) i j z := by
  have D : adv f (secondForm f j i) z =
      adv f (lapse f) z * lcEntry f none j i z + lapse f z * adv f (lcEntry f none j i) z :=
    WCalc.mul f (lapse_smooth hf) (entry_smooth hf none j i) z
  have E : (∑ b, dx (beta f b) j z * secondForm f b i z) =
      lapse f z * ∑ b, dx (beta f b) j z * lcEntry f none b i z := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [secondForm]; ring
  have C : Cov.hess f (lapse f) i j z = dx (dx (lapse f) i) j z -
      ∑ b, dx (lapse f) b z * intrinsic f b j i z := by
    rw [Cov.hess]
    apply congrArg (_ - ·)
    exact sum_congr rfl fun b _ => congrArg (dx (lapse f) b z * ·)
      (congrFun (Cov.csym f b i j) z)
  rw [normal_transport hf,mul_sub,mul_add,normal_dot hf,normal_dot' hf,D,E,C,acceleration_dx hf]
  ring

#print axioms normal_geometric
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
