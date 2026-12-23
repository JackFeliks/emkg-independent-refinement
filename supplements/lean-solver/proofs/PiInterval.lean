import proofs.Guard
import Mathlib.Analysis.Real.Pi.Bounds

/-! Compare the actual finite rational sums evaluated by the guard to the
independently proved decimal bounds from Mathlib. All finite comparisons
reduce in the kernel. No transcendental identity for these sums is needed. -/
namespace EMKG.Guard

set_option maxHeartbeats 2000000 in
private theorem endpoint_comparisons :
    0 < piInterval.1 ∧ piInterval.1 < (3.14159265358979323846 : ℚ) ∧
    (3.14159265358979323847 : ℚ) < piInterval.2 := by
  decide +kernel

/-- The actual guard interval strictly encloses real π. -/
theorem pi_enclosed :
    0 < piInterval.1 ∧ (piInterval.1 : ℝ) < Real.pi ∧ Real.pi < (piInterval.2 : ℝ) := by
  obtain ⟨hp, hl, hu⟩ := endpoint_comparisons
  have lower := (Rat.cast_lt (K := ℝ)).mpr hl
  have upper := (Rat.cast_lt (K := ℝ)).mpr hu
  rw [Rat.cast_ofScientific] at lower upper
  exact ⟨hp, lower.trans Real.pi_gt_d20, Real.pi_lt_d20.trans upper⟩

/-- Rational lower and upper mesh bounds are exactly the arguments in
EMKG.Guard.report. -/
def meshLo (n : ℕ) : ℚ := 2 * piInterval.1 / n
def meshHi (n : ℕ) : ℚ := 2 * piInterval.2 / n
noncomputable def meshReal (n : ℕ) : ℝ := 2 * Real.pi / n

theorem mesh_enclosed {n : ℕ} (hn : 0 < n) :
    0 < meshLo n ∧ (meshLo n : ℝ) < meshReal n ∧ meshReal n < (meshHi n : ℝ) := by
  obtain ⟨hp, hl, hu⟩ := pi_enclosed
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨div_pos (mul_pos zero_lt_two hp) (Nat.cast_pos.mpr hn), ?_, ?_⟩
  · rw [meshLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, meshReal]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hl zero_lt_two) hn'
  · rw [meshHi, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, meshReal]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu zero_lt_two) hn'

end EMKG.Guard
