import SymBase
import ActualSmooth

/-! A symmetry retained by the input is retained by any uniquely
determined endpoint. No translation invariance of a choice function
is assumed. If the endpoint lacks the symmetry, the translated endpoint
is a second solution with exactly the same observed jump. -/
noncomputable section
namespace EMKG.Full.Selector
open EMKG.Full.Algebra Relative PositiveStep
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (edge turn rawCurl)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {n : ℕ}

variable {h κ e μ k : ℝ} {x y : Phase (Grid n)} {U : Region}

theorem translate_omega (d : Grid n) (x y : Phase (Grid n)) :
    omega (translate d x) (translate d y) = omega x y := by
  change omega (fromSites fun z => site x (d+z)) (fromSites fun z => site y (d+z)) =
    omega (fromSites (site x)) (fromSites (site y))
  rw [omega_fromSites, omega_fromSites]
  exact Equiv.sum_comp (Equiv.addLeft d) (fun z => pointOmega (site x z) (site y z))

theorem translate_H (d : Grid n) (hh : h ≠ 0) (he : e ≠ 0) (κ μ : ℝ)
    (x : Phase (Grid n)) :
    H (moves n) h κ e μ (translate d x) = H (moves n) h κ e μ x := by
  rw [H_eq (moves n) h κ e μ hh he]
  simp only [energy, translate_slots]
  exact Equiv.sum_comp (Equiv.addLeft d)
    (fun z => density κ e μ (slots (base h) (J (moves n) h) x z))

theorem translate_canonical (d : Grid n) (hh : h ≠ 0) (he : e ≠ 0)
    (hc : Canonical (H (moves n) h κ e μ) omega x y) :
    Canonical (H (moves n) h κ e μ) omega (translate d x) (translate d y) := by
  intro w
  have hd := hc (translate (-d) w)
  have heq : (fun s : ℝ => H (moves n) h κ e μ (translate d x + s • w)) =
      (fun s : ℝ => H (moves n) h κ e μ (x + s • translate (-d) w)) := by
    funext s
    rw [← translate_H d hh he κ μ (x + s • translate (-d) w), map_add, map_smul,
      translate_cancel]
  have hw := translate_omega d y (translate (-d) w)
  rw [translate_cancel] at hw
  rw [heq, hw]
  exact hd

theorem translate_update (d : Grid n) (hh : h ≠ 0) (he : e ≠ 0)
    (hu : Update (moves n) h κ e μ k x y) :
    Update (moves n) h κ e μ k (translate d x) (translate d y) := by
  obtain ⟨a,hs,hc⟩ := hu
  refine ⟨translate d a, ?_, ?_⟩
  · rw [← map_sub, hs, map_smul]
  · have hg := translate_canonical d hh he hc
    unfold mid at *
    rw [map_smul, map_add] at hg
    exact hg

theorem translate_fixed (d : Grid n) (hx : ∀ i, site x (d+i) = site x i) :
    translate d x = x :=
  congrArg fromSites (funext hx)

theorem invariant_next (d : Grid n) (he : e ≠ 0)
    (hx : ∀ i, site x (d+i) = site x i) (hy : Inside (moves n) (spacing n) U y)
    (hu : Update (moves n) (spacing n) κ e μ k x y)
    (uniq : ∀ z, Inside (moves n) (spacing n) U z →
      Update (moves n) (spacing n) κ e μ k x z → z = y) :
    ∀ i, site y (d+i) = site y i := by
  have upd := translate_update d (Repair.ProductWords.step_pos _).ne' he hu
  rw [translate_fixed d hx] at upd
  have eq := uniq _ (translate_inside d hy) upd
  intro i
  rw [← translate_site, eq]

theorem constant_next (he : e ≠ 0)
    (hx : ∀ i j, site x i = site x j) (hy : Inside (moves n) (spacing n) U y)
    (hu : Update (moves n) (spacing n) κ e μ k x y)
    (uniq : ∀ z, Inside (moves n) (spacing n) U z →
      Update (moves n) (spacing n) κ e μ k x z → z = y) :
    ∀ i j, site y i = site y j := by
  intro i j
  simpa only [sub_add_cancel] using invariant_next (i-j) he (fun z => hx _ z) hy hu uniq j

#print axioms translate_H
#print axioms translate_update
#print axioms constant_next
end EMKG.Full.Selector
