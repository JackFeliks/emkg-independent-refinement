import ActualFree
import BracketNorm
import TorusLimit

/-! Torus translations act on the whole phase, including both link
orientations and the mixed stencils in the raw magnetic curl. -/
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

def translate (d : Grid n) : Phase (Grid n) →ₗ[ℝ] Phase (Grid n) where
  toFun x := fromSites fun z => site x (d+z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_site (d : Grid n) (x : Phase (Grid n)) (z : Grid n) :
    site (translate d x) z = site x (d+z) := rfl

theorem translate_cancel (d : Grid n) (x : Phase (Grid n)) :
    translate d (translate (-d) x) = x := by
  change fromSites (fun z => site x (-d + (d+z))) = x
  simp only [← add_assoc, neg_add_cancel, zero_add, from_site]

private theorem mv (d z : Grid n) (i : Fin 3) : moves n i (d+z) = d + moves n i z :=
  add_assoc d z _

private theorem back (d z : Grid n) (i : Fin 3) :
    (moves n i).symm (d+z) = d + (moves n i).symm z := by
  apply (moves n i).injective
  rw [Equiv.apply_symm_apply, mv, Equiv.apply_symm_apply]

theorem translate_J (d : Grid n) (h : ℝ) (x : Phase (Grid n)) (z : Grid n) :
    J (moves n) h z (translate d x) = J (moves n) h (d+z) x := by
  change ((0:ℝ), observeG (moves n) h z (translate d x).1,
      MatterLift.extract (moves n) h z (translate d x).2) =
    ((0:ℝ), observeG (moves n) h (d+z) x.1, MatterLift.extract (moves n) h (d+z) x.2)
  simp [observeG, MatterLift.extract, MatterLift.signed, edge, rawCurl, turn, mv, back, translate, fromSites, site]

theorem translate_slots (d : Grid n) (h : ℝ) (x : Phase (Grid n)) (z : Grid n) :
    slots (base h) (J (moves n) h) (translate d x) z =
      slots (base h) (J (moves n) h) x (d+z) := by
  unfold slots
  rw [translate_J]

theorem translate_inside (d : Grid n) {h : ℝ} {U : Region} {x : Phase (Grid n)}
    (hx : Inside (moves n) h U x) : Inside (moves n) h U (translate d x) := by
  intro z
  rw [translate_slots]
  exact hx _

private theorem translate_jump_le (d : Grid n) (h : ℝ) (x y : Phase (Grid n)) :
    jump (moves n) h (translate d x) (translate d y) ≤ jump (moves n) h x y := by
  unfold jump
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  intro z
  rw [← map_sub, translate_J]
  exact norm_le_pi_norm (fun j => J (moves n) h j (y-x)) _

theorem translate_jump (d : Grid n) (h : ℝ) (x y : Phase (Grid n)) :
    jump (moves n) h (translate d x) (translate d y) = jump (moves n) h x y := by
  refine le_antisymm (translate_jump_le d h x y) ?_
  have rev := translate_jump_le (-d) h (translate d x) (translate d y)
  have hc (z : Phase (Grid n)) : translate (-d) (translate d z) = z := by
    simpa only [neg_neg] using translate_cancel (-d) z
  rw [hc, hc] at rev
  exact rev

#print axioms translate_J
#print axioms translate_jump
end EMKG.Full.Selector
