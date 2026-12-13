import TubeFromSpeed
import Boundary

/-! Convexity preserves the clearance of the reference segment.
Both perturbed endpoints stay in the same comparison region even when
the duration of the candidate step is shortened about its midpoint. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Relative
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576

theorem inside_add {G : Type} [Fintype G] {T : Shifts G} {h ρ : ℝ} {U : Region}
    {u p : Phase G} (buf : BufferAt U T h u ρ) (hr : 0 < ρ)
    (small : defectSq T h p ≤ ρ^2) : Inside T h U (u+p) := by
  intro i
  apply buf i
  have bound : ‖J T h i p‖^2 ≤ defectSq T h p :=
    Finset.single_le_sum (f := fun j => ‖J T h j p‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [slots, slots, add_sub_add_left_eq_sub, ← map_sub, add_sub_cancel_left]
  exact le_of_sq_le_sq (bound.trans small) hr.le

private theorem segment_inside {G : Type} [Fintype G] {T : Shifts G} {h l : ℝ}
    {U : Region} {x y : Phase G} (hx : Inside T h U x) (hy : Inside T h U y)
    (hl : 0 ≤ l) (le : l ≤ 1) : Inside T h U (x + l • (y - x)) := by
  intro i
  have H := U.hv.add_smul_sub_mem (hx i) (hy i) (show l ∈ Set.Icc (0:ℝ) 1 from ⟨hl,le⟩)
  simp only [slots, map_add, map_smul, map_sub, add_sub_add_left_eq_sub, add_assoc] at H ⊢
  exact H

theorem shrink_inside {G : Type} [Fintype G] {T : Shifts G} {h ρ l : ℝ} {U : Region}
    {u v p q : Phase G} (bu : BufferAt U T h u ρ) (bv : BufferAt U T h v ρ)
    (hr : 0 < ρ) (small : defectSq T h p ≤ (ρ/8)^2)
    (ball : defectSq T h (q-p) ≤ (ρ/4)^2) (hl : 0 ≤ l) (le : l ≤ 1) :
    Inside T h U (mid v u + l • (u - mid v u)) ∧
    Inside T h U (mid v u + l • (v - mid v u)) ∧
    Inside T h U (mid v u + l • (u - mid v u) + p) ∧
    Inside T h U (mid v u + l • (v - mid v u) + q) := by
  have hp : defectSq T h p ≤ ρ^2 := by nlinarith only [small, sq_nonneg ρ]
  have hq : defectSq T h q ≤ ρ^2 := by
    have same : defectSq T h (-p) = defectSq T h p := by
      simp only [defectSq, mass, map_neg, norm_neg]
    have jump := jump_sq T h (-p) (q-p)
    rw [sub_neg_eq_add, sub_add_cancel, same] at jump
    nlinarith only [jump,small,ball,sq_nonneg ρ]
  have hu : Inside T h U u := fun i => bu i _ (by rw [sub_self,norm_zero]; exact hr.le)
  have hv : Inside T h U v := fun i => bv i _ (by rw [sub_self,norm_zero]; exact hr.le)
  have hm := inside_mid T h U u v hu hv
  have shifted (z : Phase G) (hz : defectSq T h z ≤ ρ^2) : Inside T h U (mid v u + z) := by
    have eq : mid v u + z = mid (v+z) (u+z) := by unfold mid; module
    rw [eq]
    exact inside_mid T h U _ _ (inside_add bu hr hz) (inside_add bv hr hz)
  have eq (w z : Phase G) : mid v u + l • (w - mid v u) + z =
      mid v u + z + l • ((w+z) - (mid v u+z)) := by
    rw [add_sub_add_right_eq_sub, add_right_comm]
  refine ⟨segment_inside hm hu hl le,segment_inside hm hv hl le,?_,?_⟩
  · rw [eq u p]
    exact segment_inside (shifted p hp) (inside_add bu hr hp) hl le
  · rw [eq v q]
    exact segment_inside (shifted q hq) (inside_add bv hr hq) hl le

#print axioms inside_add
#print axioms shrink_inside
end EMKG.Full.PositiveStep
