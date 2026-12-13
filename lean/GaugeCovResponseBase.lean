import GaugeCovNormal

/-! The two signs of the normal response.
The shift enters with a minus sign. Subtraction of the two frozen
positive smearings recovers the original test by integration by parts. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {s v : Scalar}

theorem normal_current_work (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (t : ℝ) :
    spatialIntegral (normalCurrent κ e f s (lapse f)) t -
      (∑ i, spatialIntegral (fun z => dx s i z * (beta f i z * H κ e μ f z)) t) =
    spatialIntegral (weakWork s (normalB κ e f) (normalF κ e μ f)) t := by
  let c := realizedCoefficients e μ f 0
  let L (i : Axis) (z : SpaceTime) := dx s i z * (beta f i z * H κ e μ f z)
  have A (i : Axis) : Continuous (L i) :=
    ((S.spatial i).mul ((beta_test hf hp i).mul (H_test κ e μ hf hp))).left.continuous
  rw [← pair_integral hk e hf hp c S (lapse_test hf hp),← spatialIntegral_sum L A]
  exact normal_action hk e μ hf hp c S t

theorem normal_signed {b : Scalar} {F : Axis → Scalar}
    (S : Test s) (Y : Test b) (Z : ∀ i, Test (F i)) (t : ℝ) :
    spatialIntegral (weakWork (freezeTest (Smearing.high S).a) b F) t -
      spatialIntegral (weakWork (freezeTest (Smearing.low S).a) b F) t =
    spatialIntegral (weakWork (freezeTest s) b F) t := by
  have A := frozen_test (Smearing.high S).A
  have B := frozen_test (Smearing.low S).A
  have U : Test (localRate b F) := Y.add (Linked.sum fun i => (Z i).spatial i)
  rw [smear A Y Z,smear B Y Z,smear (frozen_test S) Y Z,
    ← spatialIntegral_sub (A.mul U).left.continuous (B.mul U).left.continuous]
  apply congrArg (fun u => spatialIntegral u t)
  funext z
  rw [← sub_mul]
  simp [freezeTest,Smearing.high,Smearing.low]

theorem pure_flow_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (ps : ∀ z, 0 < s z) :
    FieldPeriodic (pureFlow κ e μ f s) := by
  have R := normalFrame_regular hf S ps
  exact euler_periodic (continuumFlux_smooth κ e μ _ R)
    (continuumFlux_periodic κ e μ _ R (normalFrame_periodic hp S))

#print axioms normal_current_work
#print axioms normal_signed
#print axioms pure_flow_periodic

end EMKG.Full.Geometry.Charged.Jets.ADM
