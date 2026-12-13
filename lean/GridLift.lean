import TorusLimit

/-! Real representatives of the periodic grid and of its positive edges.
A step through the seam ends at the upper face of the closed box. -/
noncomputable section
namespace EMKG.Full
open Set
open Repair.ProductWords (axis step step_pos)
open scoped Real

def location (n : ℕ) (x : Grid n) : Fin 3 → ℝ :=
  fun i => spacing n * ((x i).val : ℝ)

theorem spacing_period (n : ℕ) : spacing n * ((n + 1 : ℕ) : ℝ) = 2 * π := by
  unfold spacing step
  exact div_mul_cancel₀ _ (by positivity)

theorem location_step_le (n : ℕ) (x : Grid n) (i : Fin 3) :
    location n x i + spacing n ≤ 2 * π := by
  have hn : ((x i).val : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt (x i))
  have hs : 0 < spacing n := step_pos _
  have bound := mul_le_mul_of_nonneg_left hn hs.le
  rwa [mul_add, mul_one, spacing_period] at bound

theorem location_mem (n : ℕ) (x : Grid n) (i : Fin 3) :
    location n x i ∈ Icc 0 (2 * π) := by
  have hs : 0 < spacing n := step_pos _
  exact ⟨mul_nonneg hs.le (Nat.cast_nonneg _),
    (le_add_of_nonneg_right hs.le).trans (location_step_le n x i)⟩

private theorem next_period (n : ℕ) (a : ZMod (n + 1)) :
    ∃ k : ℤ, spacing n * a.val + spacing n =
      spacing n * (a + 1).val + (k : ℝ) * (2 * π) := by
  let k := (a.val + 1) / (n + 1)
  have hv : (a + 1).val = (a.val + 1) % (n + 1) := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hn : (a + 1).val + (n + 1) * k = a.val + 1 := by
    rw [hv]
    exact Nat.mod_add_div _ _
  have hr : ((a + 1).val : ℝ) + ((n + 1 : ℕ) : ℝ) * (k : ℝ) = (a.val : ℝ) + 1 := by
    exact_mod_cast hn
  refine ⟨(k : ℤ), ?_⟩
  rw [Int.cast_natCast, ← spacing_period n]
  calc
    _ = spacing n * ((a.val : ℝ) + 1) := by ring
    _ = _ := by rw [← hr]; ring

/-- A representative of the translated point in the same closed period
box, with an exact one-coordinate displacement even at the seam. -/
def forwardLocation (n : ℕ) (i : Fin 3) (x : Grid n) : Fin 3 → ℝ :=
  location n x + Pi.single i (spacing n)

theorem forward_location_mem (n : ℕ) (i : Fin 3) (x : Grid n) (j : Fin 3) :
    forwardLocation n i x j ∈ Icc 0 (2 * π) := by
  by_cases hj : j = i
  · subst j
    rw [forwardLocation, Pi.add_apply, Pi.single_eq_same]
    exact ⟨add_nonneg (location_mem n x i).1 (step_pos (n+1)).le, location_step_le n x i⟩
  · simpa only [forwardLocation, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] using
      location_mem n x j

theorem forward_location_periodic (n : ℕ) (i : Fin 3) (x : Grid n) (j : Fin 3) :
    ∃ k : ℤ, forwardLocation n i x j =
      location n (moves n i x) j + (k : ℝ) * (2 * π) := by
  by_cases hj : j = i
  · subst j
    simpa only [forwardLocation, location, moves, Equiv.coe_addRight, axis,
      Pi.add_apply, Pi.single_eq_same] using next_period n (x i)
  · refine ⟨0, ?_⟩
    simp [forwardLocation, location, moves, axis, Pi.single_eq_of_ne hj]

theorem forward_location_dist (n : ℕ) (i : Fin 3) (x : Grid n) :
    ‖forwardLocation n i x - location n x‖ ≤ spacing n := by
  have hs : 0 < spacing n := step_pos _
  rw [forwardLocation, add_sub_cancel_left]
  apply (pi_norm_le_iff_of_nonneg hs.le).mpr
  intro j
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same, Real.norm_of_nonneg hs.le]
  · rw [Pi.single_eq_of_ne hj, norm_zero]
    exact hs.le

theorem forward_lift (n : ℕ) (_hs : spacing n ≤ 1) (i : Fin 3) (x : Grid n) :
    ∃ z : Fin 3 → ℝ, ‖z - location n x‖ ≤ spacing n ∧
      (∀ j, z j ∈ Icc 0 (2 * π + 1)) ∧
      ∀ j, ∃ k : ℤ, z j = location n (moves n i x) j + (k : ℝ) * (2 * π) := by
  refine ⟨forwardLocation n i x, forward_location_dist n i x, ?_,
    forward_location_periodic n i x⟩
  intro j
  exact Icc_subset_Icc_right (le_add_of_nonneg_right zero_le_one) (forward_location_mem n i x j)

#print axioms location_mem
#print axioms forward_location_mem
#print axioms forward_location_periodic
#print axioms forward_lift
end EMKG.Full
