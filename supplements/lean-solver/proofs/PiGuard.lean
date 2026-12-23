import proofs.PiInterval

/-! The integer maxima give a real seven-slot jump and real mesh budget.
These conclusions refer only to successful exact classifications. -/
namespace EMKG.Guard

/-- Each slot uses the square root of its exact rational squared norm.
Only centered and rough have the factor 1/4 inside that squared norm. -/
noncomputable def sevenJump (s : Maxima) (h : ℝ) : ℝ :=
  max (max (Real.sqrt (norm2 s.gravityX))
        (max (Real.sqrt (norm2 s.gravityP)) (Real.sqrt (norm2 s.matter))))
      (max (max (Real.sqrt (norm2 s.centered true) / h) (Real.sqrt (norm2 s.rough true) / h))
           (max (Real.sqrt (norm2 s.scalar) / h) (Real.sqrt (norm2 s.curl) / h)))

noncomputable def realBudget (n : ℕ) (k : ℚ) : ℝ :=
  Real.sqrt (Real.sqrt (meshReal n) + k)

private noncomputable def squared (s : Maxima) (h : ℝ) : ℝ :=
  max (s.direct : ℝ) ((s.diff : ℝ) / (h*h))

/-- The two rational groups collapse all seven slots without losing a maximum. -/
theorem seven_jump_formula (s : Maxima) {h : ℝ} (hh : 0 ≤ h) :
    sevenJump s h = Real.sqrt (max (s.direct : ℝ) ((s.diff : ℝ) / (h*h))) := by
  rw [Real.sqrt_monotone.map_max, Real.sqrt_div (Rat.cast_nonneg.mpr (diff_nonneg s)),
      Real.sqrt_mul_self hh, direct_slots, diff_slots]
  simp only [sevenJump, Rat.cast_max, Real.sqrt_monotone.map_max, max_div_div_right hh]

private theorem squared_anti (s : Maxima) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    squared s b ≤ squared s a :=
  max_le_max le_rfl (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr (diff_nonneg s))
    (mul_pos ha ha) (mul_self_le_mul_self ha.le hab))

private theorem within_endpoint (s : Maxima) {lo hi k : ℚ} (hl : 0 < lo)
    (tag : classify s.direct s.diff lo hi k = .ok "within") :
    squared s lo ≤ Real.sqrt lo + k := by
  have ok := within_budget s hl le_rfl tag
  have bound := (Rat.cast_le (K := ℝ)).mpr ok
  simp only [Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div] at bound
  apply sub_le_iff_le_add.mp
  apply le_trans (le_max_right 0 _)
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact bound

private theorem above_endpoint (s : Maxima) {lo hi k : ℚ} (hh : 0 < hi)
    (tag : classify s.direct s.diff lo hi k = .ok "above") :
    Real.sqrt hi + k < squared s hi := by
  have no := above_budget s hh le_rfl tag
  have strict := (Rat.cast_lt (K := ℝ)).mpr no
  simp only [Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div] at strict
  apply lt_of_not_ge
  intro h
  have hmax := max_le (Real.sqrt_nonneg _) (sub_le_iff_le_add.mpr h)
  have bound := mul_self_le_mul_self (le_max_left 0 _) hmax
  rw [Real.mul_self_sqrt (Rat.cast_nonneg.mpr hh.le)] at bound
  exact (not_le_of_gt strict) bound

/-- Any successful lower-endpoint inclusion certifies the real jump budget
at h = 2π/n. This implication does not inspect the displayed Float ratio. -/
theorem within_real (s : Maxima) {n : ℕ} (hn : 0 < n) {k : ℚ}
    (tag : classify s.direct s.diff (meshLo n) (meshHi n) k = .ok "within") :
    sevenJump s (meshReal n) ≤ realBudget n k := by
  obtain ⟨hl, hm, _⟩ := mesh_enclosed hn
  have hl' : 0 < (meshLo n : ℝ) := Rat.cast_pos.mpr hl
  rw [seven_jump_formula s (hl'.trans hm).le, realBudget]
  apply Real.sqrt_le_sqrt
  exact (squared_anti s hl' hm.le).trans
    ((within_endpoint s hl tag).trans (add_le_add (Real.sqrt_le_sqrt hm.le) le_rfl))

/-- Any successful upper-endpoint exclusion certifies strict failure of the
real budget for nonnegative k. -/
theorem above_real (s : Maxima) {n : ℕ} (hn : 0 < n) {k : ℚ} (hk : 0 ≤ k)
    (tag : classify s.direct s.diff (meshLo n) (meshHi n) k = .ok "above") :
    realBudget n k < sevenJump s (meshReal n) := by
  obtain ⟨hl, hm, hu⟩ := mesh_enclosed hn
  have hp := (Rat.cast_pos (K := ℝ) |>.mpr hl).trans hm
  have hh : 0 < meshHi n := Rat.cast_pos.mp (hp.trans hu)
  rw [seven_jump_formula s hp.le, realBudget]
  apply Real.sqrt_lt_sqrt (add_nonneg (Real.sqrt_nonneg _) (Rat.cast_nonneg.mpr hk))
  exact lt_of_le_of_lt (add_le_add (Real.sqrt_le_sqrt hu.le) le_rfl)
    ((above_endpoint s hh tag).trans_le (squared_anti s hp hu.le))

end EMKG.Guard
