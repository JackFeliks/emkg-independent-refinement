import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RowBridge

/- Fix the incoming state. Translate the trial centre to zero and divide
   each endpoint coordinate by its positive certified radius. The variable
   now lies in the sup-norm unit ball, and A includes this scaling.
   The two analytic row bounds remain hypotheses. -/
noncomputable section
namespace RowBridge

open scoped NNReal
open Metric

variable {ι : Type} [Fintype ι]

def update (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (R : (ι → ℝ) → (ι → ℝ))
    (y : ι → ℝ) : ι → ℝ := y - A (R y)

/-- One checked row per output coordinate. Only the smaller box must be
    mapped into itself. The square preconditioner is proved bijective. -/
theorem root_of_checked_rows
    (r : ι → Row) (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (R : (ι → ℝ) → (ι → ℝ))
    (D : Set (ι → ℝ)) (box : closedBall 0 1 ⊆ D)
    (ok : ∀ i, checkRow (r i) = true)
    (centre : ∀ i, |update A R 0 i| ≤ ((r i).d : ℝ) / 65536)
    (pairs : ∀ y ∈ D, ∀ z ∈ D, ∀ i, |update A R y i - update A R z i| ≤
      ((r i).a.sum : ℝ) / 65536 * ‖y - z‖) :
    Function.Bijective A ∧ ∃ y ∈ closedBall (0 : ι → ℝ) 1, R y = 0 ∧
      ∀ z ∈ D, R z = 0 → z = y := by
  let T := update A R
  let B := closedBall (0 : ι → ℝ) 1
  have zeroB : (0 : ι → ℝ) ∈ B := mem_closedBall_self (by norm_num)
  have total (i : ι) : ((r i).a.sum : ℝ) + (r i).d ≤ 65535 := by
    have h : (r i).a.sum + (r i).d ≤ 65535 :=
      Nat.le_of_lt_succ (sound (r i) (ok i)).2.2.2
    exact_mod_cast h
  have lip (y : ι → ℝ) (hy : y ∈ D) (z : ι → ℝ) (hz : z ∈ D) :
      dist (T y) (T z) ≤ 65535 / 65536 * dist y z := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine (pairs y hy z hz i).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (total i)) (by norm_num)
  have image (y : ι → ℝ) (hy : y ∈ B) : ‖T y‖ ≤ 65535 / 65536 := by
    have yn : ‖y‖ ≤ 1 := by simpa [B, mem_closedBall] using hy
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    have h := pairs y (box hy) 0 (box zeroB) i
    rw [sub_zero] at h
    calc
      ‖T y i‖ ≤ ‖T y i - T 0 i‖ + ‖T 0 i‖ := norm_le_norm_sub_add _ _
      _ ≤ ((r i).a.sum : ℝ) / 65536 * ‖y‖ + (r i).d / 65536 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add h (centre i)
      _ ≤ ((r i).a.sum : ℝ) / 65536 * 1 + (r i).d / 65536 :=
        add_le_add_left (mul_le_mul_of_nonneg_left yn (by positivity)) _
      _ ≤ 65535 / 65536 := by linarith [total i]
  -- The spare integer unit permits a small translation in every direction.
  have localRange (v : ι → ℝ) (hv : ‖v‖ ≤ 1 / 65536) :
      ∃ y ∈ B, A (R y) = v := by
    let F : (ι → ℝ) → (ι → ℝ) := fun y => T y + v
    have selfMap : Set.MapsTo F B B := by
      intro y hy
      rw [mem_closedBall, dist_zero_right]
      exact (norm_add_le (T y) v).trans
        ((add_le_add (image y hy) hv).trans (by norm_num))
    let k : ℝ≥0 := ⟨65535 / 65536, by norm_num⟩
    have contract : ContractingWith k (selfMap.restrict F B B) := by
      refine ⟨NNReal.coe_lt_one.mp (by change (65535 : ℝ) / 65536 < 1; norm_num),
        lipschitzWith_iff_dist_le_mul.mpr ?_⟩
      intro y z
      change dist (T y + v) (T z + v) ≤ 65535 / 65536 * dist (y : ι → ℝ) (z : ι → ℝ)
      rw [dist_add_right]
      exact lip y (box y.property) z (box z.property)
    obtain ⟨y, hy, fix, _⟩ := ContractingWith.exists_fixedPoint'
      isClosed_closedBall.isComplete selfMap contract zeroB (edist_ne_top _ _)
    change y - A (R y) + v = y at fix
    exact ⟨y, hy, add_left_cancel ((sub_add_cancel y (A (R y))).trans fix.symm)⟩
  have surj : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    apply Filter.mem_of_superset (closedBall_mem_nhds 0 (show (0 : ℝ) < 1 / 65536 by norm_num))
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    obtain ⟨y, _, h⟩ := localRange v hv
    exact ⟨R y, h⟩
  have inj := LinearMap.injective_iff_surjective.mpr surj
  obtain ⟨y, hy, h⟩ := localRange 0 (by norm_num)
  have root : R y = 0 := inj (h.trans (map_zero A).symm)
  refine ⟨⟨inj, surj⟩, y, hy, root, ?_⟩
  intro z hz other
  have hdist := lip z hz y (box hy)
  simp only [T, update, other, root, map_zero, sub_zero] at hdist
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := z) (y := y)])

#print axioms root_of_checked_rows

end RowBridge

