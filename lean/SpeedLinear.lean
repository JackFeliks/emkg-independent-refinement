import SpeedBound

/-! Compact constants are fixed before the spatial increment coefficient. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem linear_speed (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h C : ℝ) (x a : Phase I),
      0 < h → 0 ≤ C → Inside T h U x → (∀ i j, ‖J T h (T i j) x - J T h j x‖ ≤ C*h) →
      Canonical (H T h κ e μ) omega x a → ∀ i, ‖J T h i a‖ ≤ L*(1+C) := by
  obtain ⟨B,hB,bnd⟩ := compact_siteGrad U κ e μ
  obtain ⟨L,hL,lip⟩ := gradient_increments U κ e μ
  refine ⟨max (24*B) (36*L), by positivity, ?_⟩
  intro I _ T h C x a hh hC hx inc ha i
  have side (σ : Bool) : ‖J T h i (fromSites (siteScatter T h κ e μ σ x))‖ ≤
      6*(4*B+6*(L*C)) := by
    have hg : Speed.Incr T (siteGrad T h κ e μ σ x) (L*C*h) := by
      intro j y
      rw [mul_assoc]
      exact (lip T h x hx σ _ _).trans (mul_le_mul_of_nonneg_left (inc j y) hL)
    exact (Speed.scatter_control T h σ _ hh hB (mul_nonneg hL hC) (bnd T h x hx σ) hg).observed
      hh (by positivity) i
  apply le_trans (b := 6*(4*B+6*(L*C)))
  swap
  · rw [show 6*(4*B+6*(L*C)) = 24*B+36*L*C by ring,mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)
  rw [canonical_scatter T h κ e μ U x a hh.ne' he hx ha, map_smul, map_add, norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 2),two_mul]
  exact (norm_add_le _ _).trans (add_le_add (side true) (side false))

#print axioms linear_speed
end EMKG.Full.Selector
