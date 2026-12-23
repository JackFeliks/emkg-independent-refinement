import proofs.PiGuard

namespace EMKG.Guard

private theorem ok_bind {α β} {x : Except String α} {f : α → Except String β} {y : β}
    (h : x >>= f = Except.ok y) : ∃ a, x = Except.ok a ∧ f a = Except.ok y := by
  cases x with
  | error msg => contradiction
  | ok a => exact ⟨a, rfl, h⟩

/-- A successful report preserves the exact tag through every display-only
operation and implies strictly positive dimensions and step parameters. -/
theorem report_tag {s : Maxima} {n kn kd : ℕ} {r : JumpReport}
    (h : report s n kn kd = .ok r) :
    0 < n ∧ 0 < kn ∧ 0 < kd ∧
      classify s.direct s.diff (meshLo n) (meshHi n) (mkRat kn kd) = .ok r.guard := by
  unfold report at h
  generalize he : piInterval = p at h
  rcases p with ⟨lo, hi⟩
  dsimp only at h
  split at h
  · contradiction
  · rename_i valid
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at valid
    refine ⟨Nat.pos_of_ne_zero valid.1.1, Nat.pos_of_ne_zero valid.1.2,
      Nat.pos_of_ne_zero valid.2, ?_⟩
    simp only [pure_bind] at h
    obtain ⟨tag, cert, h⟩ := ok_bind h
    obtain ⟨kf, _, h⟩ := ok_bind h
    split at h
    · contradiction
    · obtain ⟨out, _, h⟩ := ok_bind h
      split at h
      · contradiction
      · cases h
        rw [meshLo, meshHi, he]
        exact cert


private theorem tag_cases {d f lo hi k : ℚ} {tag : String}
    (h : classify d f lo hi k = .ok tag) : tag = "within" ∨ tag = "above" := by
  unfold classify at h
  split at h
  · exact Or.inl (Except.ok.inj h).symm
  · split at h
    · contradiction
    · exact Or.inr (Except.ok.inj h).symm

/-- The actual public function, when successful, returns the correct verdict
for the real jump calculated from the exact seven integer maxima it computed.
No correctness hypothesis on the diagnostic floating-point columns is needed. -/
theorem jump_real {x y : FloatArray} {kn kd : ℕ} {r : JumpReport}
    (h : jump x y kn kd = .ok r) :
    ∃ s, maxima x y = .ok s ∧ 0 < x.size / 22 ∧ 0 < kn ∧ 0 < kd ∧
      let J := sevenJump s (meshReal (x.size / 22))
      let B := realBudget (x.size / 22) (kn / (kd : ℚ))
      ((r.guard = "within" ∧ J ≤ B) ∨ (r.guard = "above" ∧ B < J)) := by
  unfold jump at h
  split at h
  · contradiction
  · simp only [pure_bind] at h
    obtain ⟨s, hs, success⟩ := ok_bind h
    obtain ⟨hn, hk, hd, cert⟩ := report_tag success
    rw [Rat.mkRat_eq_div] at cert
    simp only [Int.cast_natCast] at cert
    refine ⟨s, hs, hn, hk, hd, ?_⟩
    rcases tag_cases cert with hw | ha
    · rw [hw] at cert
      exact Or.inl ⟨hw, within_real s hn cert⟩
    · rw [ha] at cert
      exact Or.inr ⟨ha, above_real s hn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) cert⟩

end EMKG.Guard
