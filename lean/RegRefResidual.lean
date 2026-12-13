import RegRefLength

/-! The forward difference of the *observed* consistency residual is cubic,
including at the periodic seam and on the oriented link observables. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation Length
open Repair.ProductWords (axis)
open scoped ContDiff
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem signed_edge_residual (τ P : ℝ) (hP : 0 ≤ P)
    (R : StagePoint → CanonicalPoint) (hr : ContDiff ℝ ∞ R)
    (per : ∀ s, PeriodicBox (fun p => R (s,p)))
    (n : ℕ) (t : ℝ) (hh : spacing n ≤ 1) (ht : t ∈ Icc 0 τ)
    (i : Axis) (bound : LengthBound τ P (edgeProfile R n i)) :
    let r := fromSites (fun x => signedError (spacing n) (fun s => R (s,sampleAt n t x)))
    ∀ x, ‖J (moves n) (spacing n) x (Selector.translate (axis (n+1) i) r - r)‖ ≤
      (2*P)*(spacing n)^3 := by
  let h := spacing n
  let d := axis (n+1) i
  let F := edgeProfile R n i
  have sm : ContDiff ℝ ∞ F :=
    ((hr.comp (contDiff_id.add contDiff_const)).sub hr).const_smul _
  have perF (s : ℝ) : PeriodicBox (fun p => F (s,p)) := by
    intro u a x y H
    have eq := per s u a x y H
    have trans := per s u a (x+Pi.single i (spacing n)) (y+Pi.single i (spacing n))
      (fun j => by
        obtain ⟨k,hk⟩ := H j
        refine ⟨k,?_⟩
        rw [Pi.add_apply,Pi.add_apply,hk,add_right_comm])
    simp only [F,edgeProfile,edgeOffset,Prod.mk_add_mk,add_zero,trans,eq]
  have bd := direct_signed_residual τ P hP F sm perF bound n t hh ht
  let r := fun x => signedError h (fun s => R (s,sampleAt n t x))
  let u := fun x => signedError h (fun s => F (s,sampleAt n t x))
  have pos : 0 < h := Repair.ProductWords.step_pos _
  have lift (x : Grid n) (s : ℝ) :
      R ((s,sampleAt n t x) + edgeOffset n i) = R (s,sampleAt n t (d+x)) := by
    simp only [sampleAt,edgeOffset,Prod.mk_add_mk,add_zero]
    rw [show d+x = moves n i x from add_comm d x]
    exact per _ _ _ _ _ (forward_location_periodic n i x)
  have diff : Selector.translate d (fromSites r) - fromSites r = h • fromSites u := by
    change fromSites (fun x => r (d+x) - r x) = fromSites (fun x => h • u x)
    refine congrArg fromSites (funext fun x => ?_)
    simp only [r,u,signedError,F,edgeProfile,lift]
    rw [← smul_add,smul_comm (2:ℝ)⁻¹ (spacing n)⁻¹,← smul_sub,smul_inv_smul₀ pos.ne']
    module
  change ∀ x, ‖J (moves n) h x (Selector.translate d (fromSites r) - fromSites r)‖ ≤
    (2*P)*h^3
  intro x
  rw [diff,map_smul,norm_smul,Real.norm_of_nonneg pos.le]
  exact (mul_le_mul_of_nonneg_left (first_bound_local (moves n) h _ P hP
    (moves_commute n) bd x) pos.le).trans_eq (by unfold h; ring)

#print axioms signed_edge_residual
end EMKG.Full.PositiveStep
