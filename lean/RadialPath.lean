import IndependentRate
import Mathlib.Analysis.Convex.Gauge

/-! Scale all time steps together. The convex body can be the entire
product of admissible displacements, with no center chosen from a
future reference trajectory. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k : ℝ} {U : Region} {n N : ℕ}

theorem radial_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hc : IsCompact S) (hv : Convex ℝ S)
    (h₀ : S ∈ 𝓝 0) (g : E → E) (hg : ContinuousOn g S)
    (apriori : ∀ q ∈ S, ∀ l ∈ Ioc (0 : ℝ) 1, q = l • g q → q ∈ interior S) :
    ∃ q ∈ S, q = g q := by
  let c (x : E) := (max 1 (gauge S x))⁻¹
  have pos (x : E) : 0 < max 1 (gauge S x) := zero_lt_one.trans_le (le_max_left _ _)
  have bd (x : E) : c x ∈ Ioc (0:ℝ) 1 :=
    ⟨inv_pos.mpr (pos x), inv_le_one_of_one_le₀ (le_max_left _ _)⟩
  let R (x : E) := c x • x
  have cont : Continuous R :=
    (continuous_const.sup (continuous_gauge hv h₀) |>.inv₀ (fun x => (pos x).ne')).smul continuous_id
  have into (x : E) : R x ∈ S := by
    rw [← hc.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure hv h₀]
    unfold R
    rw [gauge_smul_of_nonneg (bd x).1.le]
    exact (inv_mul_le_iff₀ (pos x)).mpr (by rw [mul_one]; exact le_max_right _ _)
  have fix (x : E) (hx : x ∈ S) : R x = x := by
    simp only [R,c,max_eq_left (gauge_le_one_of_mem hx),inv_one,one_smul]
  obtain ⟨q,hq,eq⟩ := Length.compact_retract_fp
    (Length.cube_transfer fun _ => fixed_point_unit_cube) hc R cont into fix
    (R ∘ g) (cont.comp_continuousOn hg) (fun x _ => into _)
  have sq : q = c (g q) • g q := eq.symm
  have hi := (gauge_lt_one_iff_mem_interior hv h₀).mpr (apriori q hq _ (bd _) sq)
  refine ⟨q,hq,?_⟩
  have small : gauge S (g q) ≤ 1 := by
    by_contra! h
    have H := congrArg (gauge S) sq
    rw [gauge_smul_of_nonneg (bd _).1.le] at H
    unfold c at H
    rw [max_eq_right h.le, smul_eq_mul, inv_mul_cancel₀ (zero_lt_one.trans h).ne'] at H
    exact hi.ne H
  simpa only [c,max_eq_left small,inv_one,one_smul] using sq

#print axioms radial_path
end EMKG.Full.Selector
