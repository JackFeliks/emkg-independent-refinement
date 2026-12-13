import GridLift

/-! Piecewise constant readout on the closed period box. At an upper
face the last cell is used, keeping its representative within one
spacing even before passing to the periodic quotient. -/
noncomputable section
namespace EMKG.Full
open Set
open scoped Real

def cell (n : ℕ) (y : Fin 3 → ℝ) : Grid n :=
  fun i => ((min n ⌊y i / spacing n⌋₊ : ℕ) : ZMod (n + 1))

theorem cell_bounds (n : ℕ) (y : Fin 3 → ℝ) (hy : ∀ i, y i ∈ Icc 0 (2 * π))
    (i : Fin 3) :
    y i ∈ Icc (location n (cell n y) i) (location n (cell n y) i + spacing n) := by
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  have hn : min n ⌊y i / spacing n⌋₊ < n + 1 :=
    (min_le_left _ _).trans_lt (Nat.lt_succ_self n)
  simp only [location, cell, ZMod.val_natCast_of_lt hn]
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hs).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (div_nonneg (hy i).1 hs.le)))
  · rcases le_total n ⌊y i / spacing n⌋₊ with h | h
    · rw [min_eq_left h]
      have hp := spacing_period n
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hp
      exact (hy i).2.trans hp.ge
    · rw [min_eq_right h]
      have hb := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y i / spacing n))
      rw [add_mul, one_mul, mul_comm _ (spacing n)] at hb
      exact hb.le

theorem cell_dist (n : ℕ) (y : Fin 3 → ℝ) (hy : ∀ i, y i ∈ Icc 0 (2 * π)) :
    ‖location n (cell n y) - y‖ ≤ spacing n := by
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  apply (pi_norm_le_iff_of_nonneg hs.le).mpr
  intro i
  obtain ⟨hl, hu⟩ := cell_bounds n y hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

#print axioms cell_bounds
#print axioms cell_dist
end EMKG.Full
