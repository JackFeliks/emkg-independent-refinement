import RegLowBase

/-! All six groups of canonical variables have cubic *undivided*
increments using only the ordinary signed consistency bound. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation Length
open Repair.ProductWords (axis)
open scoped ContDiff
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

private theorem length_difference {F G : ℝ → CanonicalPoint} (hF : ContDiff ℝ 2 F)
    (hG : ContDiff ℝ 2 G) (s : ℝ) :
    deriv (deriv (fun a => F a - G a)) s = deriv (deriv F) s - deriv (deriv G) s := by
  have eq : deriv (fun a => F a - G a) = fun a => deriv F a - deriv G a :=
    funext fun _ => deriv_sub (hF.contDiffAt.differentiableAt (by norm_num))
      (hG.contDiffAt.differentiableAt (by norm_num))
  rw [eq]
  have df : ContDiffAt ℝ 1 (deriv F) s := hF.contDiffAt.derivWithin (by norm_num)
  have dg : ContDiffAt ℝ 1 (deriv G) s := hG.contDiffAt.derivWithin (by norm_num)
  exact deriv_sub (df.differentiableAt one_ne_zero) (dg.differentiableAt one_ne_zero)

theorem signed_edge_value (τ P : ℝ) (hP : 0 ≤ P)
    (R : StagePoint → CanonicalPoint) (hr : ContDiff ℝ ∞ R)
    (per : ∀ s, PeriodicBox (fun p => R (s,p)))
    (n : ℕ) (t : ℝ) (hh : spacing n ≤ 1) (ht : t ∈ Icc 0 τ)
    (i : Axis) (bound : LengthBound τ P R) :
    let r := fun x => signedError (spacing n) (fun s => R (s,sampleAt n t x))
    ∀ x, ‖r (axis (n+1) i + x) - r x‖ ≤ P*(spacing n)^3 := by
  let h := spacing n
  let F (p : ProfilePoint) := fun s : ℝ => R (s,p)
  let err (p : ProfilePoint) := signedError h (F p)
  have ph : 0 < h := Repair.ProductWords.step_pos (n+1)
  have incl : Icc (-h) h ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hh) hh
  have sm (p : ProfilePoint) : ContDiff ℝ 2 (F p) :=
    (contDiff_infty.mp hr 2).comp (contDiff_id.prodMk contDiff_const)
  intro r x
  let p : ProfilePoint := (t,h,forwardLocation n i x)
  let q := sampleAt n t x
  have mp : p ∈ slabBox τ 1 := ⟨ht,⟨ph.le,hh⟩,lift_box n i x⟩
  have mq : q ∈ slabBox τ 1 := ⟨ht,⟨ph.le,hh⟩,location_box n x⟩
  have near : ‖p-q‖ ≤ h := by
    rw [show q = (t,h,location n x) from rfl, show p = (t,h,forwardLocation n i x) from rfl,
      sample_dist]
    exact max_le (by simpa using ph.le) (forward_location_dist n i x)
  have seam : F p = F (sampleAt n t (axis (n+1) i + x)) := by
    rw [show axis (n+1) i + x = moves n i x from add_comm _ _]
    exact funext fun s => per s t h _ _ (forward_location_periodic n i x)
  have eq : r (axis (n+1) i + x) - r x = signedError h (fun s => F p s - F q s) := by
    change err (sampleAt n t (axis (n+1) i + x)) - err q = _
    unfold err
    rw [← seam]
    unfold signedError
    module
  rw [eq,show P*(spacing n)^3 = P*h*h^2 by unfold h; ring]
  apply signed_average ph.le
  intro s hs
  refine ⟨((sm p).sub (sm q)).contDiffAt,?_⟩
  rw [length_difference (sm p) (sm q)]
  exact ((bound s (incl hs) p mp).2 q mq rfl rfl).trans
    (mul_le_mul_of_nonneg_left near hP)

#print axioms signed_edge_value
end EMKG.Full.PositiveStep
