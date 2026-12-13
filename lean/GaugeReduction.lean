import GaugeSplit
/-! Express both projected responses with the Hamiltonian in the second slot. -/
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


theorem erase_frame (f : Fields) : erase f = frame f (lapse f) (beta f) := by
  have E : (fun z => packInitial (q (f.X z),lapse f z,fun i => beta f i z)) = f.X := by
    funext z
    have h : Real.sqrt 2 ≠ 0 := by positivity
    ext i
    fin_cases i <;> first | rfl | exact div_one _ | exact div_mul_cancel₀ _ h
  unfold frame
  rw [E]
  rfl

theorem erase_split (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    {w : Velocity} (hw : ContDiff ℝ ∞ w) (pw : FieldPeriodic w) (t : ℝ) :
    symp (flow κ e μ (erase f)) w t = symp (pureFlow κ e μ f (lapse f)) w t +
      ∑ i, symp (lieVelocity e f i (beta f i)) w t := by
  rw [erase_frame]
  exact flow_split hk e μ hf hp (lapse_test hf hp) (beta_test hf hp) hf.lapse hw pw t

theorem generated_as (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a d : Smearing) (t : ℝ) :
    generated κ e μ f (erase f) a d t =
      symp (flow κ e μ (a.apply f)) (flow κ e μ (erase f)) t -
      symp (flow κ e μ (d.apply f)) (flow κ e μ (erase f)) t := by
  have Q (m : Smearing) : response κ e μ f (erase f) m t =
      -symp (flow κ e μ (m.apply f)) (flow κ e μ (erase f)) t :=
    (response_omega κ e μ hf hp (erase_regular hf) (erase_periodic hp) m t).trans
      (symp_flip _ _ _)
  unfold generated
  rw [Q,Q,neg_sub_neg]

#print axioms erase_split
#print axioms generated_as

end ADM

end EMKG.Full.Geometry.Charged.Jets
