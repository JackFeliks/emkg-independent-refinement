import GaugeReduction
/-! Remove the common lapse and unchanged components of the shift. -/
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


theorem shift_as (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) (S : Test s) (t : ℝ) :
    generated κ e μ f (erase f) (Smearing.along i S) Smearing.unit t =
      symp (lieVelocity e f i (freezeTest s)) (flow κ e μ (erase f)) t -
      symp (lieVelocity e f i (fun _ => 0)) (flow κ e μ (erase f)) t := by
  let w := flow κ e μ (erase f)
  have hw := flow_smooth κ e μ (erase_regular hf)
  have pw : FieldPeriodic w := euler_periodic (continuumFlux_smooth κ e μ _ (erase_regular hf))
    (continuumFlux_periodic κ e μ _ (erase_regular hf) (erase_periodic hp))
  have D (d : Smearing) : symp (flow κ e μ (d.apply f)) w t =
      symp (pureFlow κ e μ f (freezeTest d.a)) w t +
        ∑ j, symp (lieVelocity e f j (freezeTest (d.v j))) w t :=
    flow_split hk e μ hf hp (frozen_test d.A) (fun j => frozen_test (d.B j))
      (fun z => d.pos (0,z.2)) hw pw t
  rw [generated_as κ e μ hf hp, D, D]
  simp only [Smearing.along, Smearing.unit, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only
    rfl
  · intro j _ h
    rw [if_neg h,sub_self]
  · simp

theorem lieAction_nil (κ e μ : ℝ) (f : Fields) (i : Axis) (t : ℝ) :
    spatialIntegral (lieAction κ e μ f i (fun _ => 0)) t = 0 := by
  have P (j : Axis) (z : SpaceTime) : dx (fun _ => (0:ℝ)) j z = 0 := by
    simp [dx,spatialD]
  simp [spatialIntegral,lieAction,P]

#print axioms shift_as

end ADM

end EMKG.Full.Geometry.Charged.Jets
