import GaugeCovResponseBase
import GaugeMetricVacuum
import GaugeReduction
import GaugeMixed

/-! The bracket with the primary-erased full flow generates the
geometric normal rate on each slice satisfying Maxwell's Gauss law.
The original field need not satisfy the primary constraints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {s v : Scalar}

theorem normal_positive (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (ps : ∀ z, 0 < s z)
    (t : ℝ) (G : ∀ x, continuumGauss e f (t,x) = 0) :
    symp (pureFlow κ e μ f s) (flow κ e μ (erase f)) t =
    spatialIntegral (weakWork s (normalB κ e f) (normalF κ e μ f)) t := by
  have hw : ContDiff ℝ ∞ (pureFlow κ e μ f s) :=
    flow_smooth κ e μ (normalFrame_regular hf S ps)
  have pw := pure_flow_periodic κ e μ hf hp S ps
  have N := lapse_test hf hp
  have E := normal_normal hk e μ hf hp S N ps hf.lapse t (ricci_vacuum κ hf hp S N t)
  have J (i : Axis) :
      symp (lieVelocity e f i (beta f i)) (pureFlow κ e μ f s) t =
      spatialIntegral (fun z => dx s i z * (beta f i z * H κ e μ f z)) t := by
    rw [symp_flip,mixed hk e μ hf hp S (beta_test hf hp i) ps i t G,neg_neg]
  rw [symp_flip,erase_split hk e μ hf hp hw pw,symp_flip (pureFlow κ e μ f (lapse f)),E,
    ← normal_current_work hk e μ hf hp S t]
  simp only [J]
  ring

theorem normal_closed (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (t : ℝ) (G : ∀ x, continuumGauss e f (t,x) = 0) :
    symp (pureFlow κ e μ f (freezeTest (Smearing.high S).a)) (flow κ e μ (erase f)) t -
      symp (pureFlow κ e μ f (freezeTest (Smearing.low S).a)) (flow κ e μ (erase f)) t =
    spatialIntegral (weakWork (freezeTest s) (normalB κ e f) (normalF κ e μ f)) t := by
  have N := lapse_test hf hp
  have W := raised_test κ e hf hp
  have Y : Test (normalB κ e f) := Linked.sum (fun i => (N.spatial i).mul (W i))
  have Z (i) : Test (normalF κ e μ f i) :=
    ((beta_test hf hp i).mul (H_test κ e μ hf hp)).add (N.mul (W i))
  rw [normal_positive hk e μ hf hp (frozen_test (Smearing.high S).A)
        (fun z => (Smearing.high S).pos (0,z.2)) t G,
      normal_positive hk e μ hf hp (frozen_test (Smearing.low S).A)
        (fun z => (Smearing.low S).pos (0,z.2)) t G]
  exact normal_signed S Y Z t

#print axioms normal_positive
#print axioms normal_closed

end EMKG.Full.Geometry.Charged.Jets.ADM
