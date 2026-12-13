import GaugeReduction
import GaugeMixed
import GaugeLieBracket

/-! The three shift generators act on the smeared momentum. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open Set Filter ConstraintContact
open scoped Topology
variable {κ e μ T : ℝ} {b f : Fields}

variable {s : Scalar}

theorem shift_momentum_sum (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (i : Axis) (S : Test s) (t : ℝ)
    (G : ∀ x, continuumGauss e f (t,x)=0) :
    spatialIntegral (fun z => dx (lapse f) i z * (s z * H κ e μ f z)) t -
      ∑ j, symp (lieVelocity e f j (beta f j)) (lieVelocity e f i s) t =
    spatialIntegral (lieAction κ e μ f i s) t := by
  let L (j : Axis) (z : SpaceTime) :=
    s z * dx (beta f j) i z * M κ e f j z - beta f j z * dx s j z * M κ e f i z
  have P (j : Axis) :
      symp (lieVelocity e f j (beta f j)) (lieVelocity e f i s) t =
        -spatialIntegral (L j) t := by
    rw [symp_flip]
    simp only [symp,lie_part]
    exact congrArg Neg.neg (lie_lie hk e hf hp i j S (beta_test hf hp j) t G)
  have C (j) : Continuous (L j) := by
    have B := beta_test hf hp j
    exact ((((S.mul (B.spatial i)).mul (M_test κ e hf hp j)).sub
      ((B.mul (S.spatial j)).mul (M_test κ e hf hp i))).left).continuous
  have D : Continuous (fun z => ∑ j, L j z) := continuous_finsetSum _ fun j _ => C j
  have Y : Continuous (fun z => dx (lapse f) i z * (s z * H κ e μ f z)) :=
    (((lapse_test hf hp).spatial i).mul (S.mul (H_test κ e μ hf hp))).left.continuous
  simp only [P,Finset.sum_neg_distrib,sub_neg_eq_add]
  rw [← spatialIntegral_sum L C,← spatialIntegral_add Y D]
  apply congrArg (fun u => spatialIntegral u t)
  funext z
  rw [lieAction,mul_left_comm (dx (lapse f) i z),← mul_assoc]

theorem tangent_assembly (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (i : Axis) (S : Test s) (t : ℝ)
    (G : ∀ x, continuumGauss e f (t,x)=0)
    (M : symp (pureFlow κ e μ f (lapse f)) (lieVelocity e f i s) t =
      -spatialIntegral (fun z => dx (lapse f) i z * (s z * H κ e μ f z)) t) :
    symp (lieVelocity e f i s) (flow κ e μ (erase f)) t =
      spatialIntegral (lieAction κ e μ f i s) t := by
  rw [symp_flip,erase_split hk e μ hf hp (lieVelocity_smooth e hf i S)
      (lieVelocity_periodic e hf hp i S) t,M,neg_add,neg_neg,← sub_eq_add_neg]
  exact shift_momentum_sum hk e μ hf hp i S t G

theorem tangent_closed (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (i : Axis) (S : Test s) (t : ℝ)
    (G : ∀ x, continuumGauss e f (t,x)=0) :
    symp (lieVelocity e f i s) (flow κ e μ (erase f)) t =
      spatialIntegral (lieAction κ e μ f i s) t :=
  tangent_assembly hk e μ hf hp i S t G
    (mixed hk e μ hf hp (lapse_test hf hp) S hf.lapse i t G)

#print axioms tangent_closed
#print axioms shift_momentum_sum
#print axioms tangent_assembly
end EMKG.Full.Geometry.Charged.Jets.ADM
