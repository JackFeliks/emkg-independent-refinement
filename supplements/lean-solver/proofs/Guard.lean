import EMKG.Guard

/-! Correctness of the unsigned binary64 alignment and the rational interval
decision in the executable guard. The endpoint arguments are conditional on
an enclosure of h. No unproved identification of binary64 or π is used. -/
namespace EMKG.Guard

/-- Alignment succeeds exactly when the scaled normal magnitude is integral,
and in that case the returned value is the required integer. -/
private theorem alignGeneral (m e q t : Nat) :
    (if t ≤ e then some (m * 2^(e-t))
     else if m % 2^(t-e) = 0 then some (m / 2^(t-e)) else none) = some q ↔
      q * 2^t = m * 2^e := by
  by_cases h : t ≤ e
  · have de : (2:Nat)^e = 2^(e-t) * 2^t := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h]
    rw [if_pos h, Option.some.injEq, de, ← Nat.mul_assoc]
    exact ⟨fun eq => by rw [eq], fun eq =>
      (Nat.mul_right_cancel (Nat.pow_pos (by decide)) eq).symm⟩
  · have de : (2:Nat)^t = 2^(t-e) * 2^e := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [if_neg h, de, ← Nat.mul_assoc]
    constructor
    · split
      · next hm =>
        intro hq
        have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
        rw [Option.some.injEq] at hq
        rw [← hq, eq]
      · intro hq
        contradiction
    · intro heq
      have hm := Nat.mul_right_cancel (Nat.pow_pos (by decide)) heq
      have hd : 2^(t-e) ∣ m := ⟨q, hm.symm.trans (Nat.mul_comm _ _)⟩
      rw [if_pos (Nat.mod_eq_zero_of_dvd hd), Option.some.injEq]
      exact Nat.mul_right_cancel (Nat.pow_pos (by decide)) ((Nat.div_mul_cancel hd).trans hm.symm)

theorem align_iff (m e q : Nat) :
    align m e = some q ↔ q * 2^819 = m * 2^e :=
  alignGeneral m e q 819

private theorem square_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*a ≤ b*b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hab ha)
    (Rat.mul_le_mul_of_nonneg_right hab (Rat.le_trans ha hab))

private theorem division_mono {d a b : Rat} (hd : 0 ≤ d) (ha : 0 < a) (hab : a ≤ b) :
    d / b ≤ d / a := by
  have hb : 0 < b := Rat.not_le.mp fun hn =>
    (Rat.not_le.mpr ha) (Rat.le_trans hab hn)
  have hn : 0 ≤ d / b := Rat.not_lt.mp fun hn =>
    (Rat.not_lt.mpr hd) (by simpa using (Rat.div_lt_iff hb).mp hn)
  apply Rat.le_of_mul_le_mul_right _ ha
  rw [Rat.div_mul_cancel (Rat.ne_of_lt ha).symm]
  have h := Rat.mul_le_mul_of_nonneg_left hab hn
  rwa [Rat.div_mul_cancel (Rat.ne_of_lt hb).symm] at h

private theorem max_mono {a b c : Rat} (h : a ≤ b) : max c a ≤ max c b := by
  rw [Rat.max_def, Rat.max_def]
  split <;> split
  · exact h
  · next ha hb => exact False.elim (hb (Rat.le_trans ha h))
  · assumption
  · exact Rat.le_refl

/-- For nonnegative differenced energy, increasing the mesh spacing can
only relax the squared jump inequality. -/
theorem fits_mono {d f a b k : Rat} (hf : 0 ≤ f) (ha : 0 < a) (hab : a ≤ b)
    (ok : fits d f a k = true) : fits d f b k = true := by
  have h := division_mono hf (Rat.mul_pos ha ha) (square_mono (Rat.le_of_lt ha) hab)
  have hr : max d (f / (b*b)) - k ≤ max d (f / (a*a)) - k := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_le_add_right]
    exact max_mono h
  simp only [fits, decide_eq_true_eq] at ok ⊢
  rcases ok with hn | hs
  · exact Or.inl (Rat.le_trans hr hn)
  · rcases Rat.le_total (a := max d (f / (b*b)) - k) (b := 0) with hn | hp
    · exact Or.inl hn
    · exact Or.inr (Rat.le_trans (square_mono hp hr) (Rat.le_trans hs hab))

/-- A 'within' certificate remains valid at every rational spacing inside
the supplied enclosure, including both endpoints. -/
theorem within_sound {d f lo hi k h : Rat} (hf : 0 ≤ f) (hl : 0 < lo)
    (hlo : lo ≤ h) (tag : classify d f lo hi k = .ok "within") :
    fits d f h k = true := by
  unfold classify at tag
  split at tag
  · next ok => exact fits_mono hf hl hlo ok
  · split at tag
    · contradiction
    · exact False.elim ((by decide : "above" ≠ "within") (Except.ok.inj tag))

/-- An 'above' certificate excludes every rational spacing inside the
enclosure. An ambiguous pair of endpoints never receives this tag. -/
theorem above_sound {d f lo hi k h : Rat} (hf : 0 ≤ f) (hp : 0 < h)
    (hhi : h ≤ hi) (tag : classify d f lo hi k = .ok "above") :
    fits d f h k = false := by
  unfold classify at tag
  split at tag
  · exact False.elim ((by decide : "within" ≠ "above") (Except.ok.inj tag))
  · split at tag
    · contradiction
    · next no =>
      exact Bool.eq_false_iff.mpr fun ok => no (fits_mono hf hp hhi ok)


set_option exponentiation.threshold 1024 in
private theorem norm2_mono {a b : Nat} (half : Bool) (hab : a ≤ b) :
    norm2 a half ≤ norm2 b half := by
  let d : Nat := if half then 2^514 else 2^512
  have hd : 0 < (d : Rat) := Rat.natCast_lt_natCast.mpr (by
    dsimp [d]
    split <;> decide)
  change mkRat a d ≤ mkRat b d
  rw [Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_lt hd).symm, Rat.div_mul_cancel (Rat.ne_of_lt hd).symm]
  exact Rat.intCast_le_intCast.mpr (Int.ofNat_le.mpr hab)

private theorem norm2_max (a b : Nat) (half : Bool) :
    norm2 (max a b) half = max (norm2 a half) (norm2 b half) := by
  rw [Rat.max_def]
  rcases Nat.le_total a b with h | h
  · rw [Nat.max_eq_right h, if_pos (norm2_mono half h)]
  · rw [Nat.max_eq_left h]
    split
    · next hab => exact Rat.le_antisymm hab (norm2_mono half h)
    · rfl

set_option exponentiation.threshold 1024 in
private theorem quarter_cancel (a : Nat) : norm2 (4*a) true = norm2 a false := by
  change mkRat (↑((4:Nat)*a)) ((4:Nat)*2^512) = mkRat (↑a) (2^512)
  rw [Int.natCast_mul]
  exact Rat.mkRat_mul_left (by decide)

/-- Three undifferentiated slots use their full squared norms. -/
theorem direct_slots (s : Maxima) :
    s.direct = max (norm2 s.gravityX) (max (norm2 s.gravityP) (norm2 s.matter)) := by
  rw [Maxima.direct, norm2_max, norm2_max]

/-- The factor 1/4 applies only to the squared centered and rough slots. -/
theorem diff_slots (s : Maxima) :
    s.diff = max (max (norm2 s.centered true) (norm2 s.rough true))
      (max (norm2 s.scalar) (norm2 s.curl)) := by
  rw [Maxima.diff, norm2_max, norm2_max, quarter_cancel, norm2_max]

theorem diff_nonneg (s : Maxima) : 0 ≤ s.diff := by
  unfold Maxima.diff norm2
  rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- The positive part avoids squaring a negative budget excess. -/
theorem fits_iff {d f h k : Rat} (hp : 0 ≤ h) :
    fits d f h k = true ↔
      let excess := max 0 (max d (f / (h*h)) - k)
      excess * excess ≤ h := by
  simp only [fits, decide_eq_true_eq]
  generalize max d (f / (h*h)) - k = r
  rw [Rat.max_def]
  split
  · next hr =>
    constructor
    · rintro (hn|hs)
      · rw [Rat.le_antisymm hn hr, Rat.zero_mul]
        exact hp
      · exact hs
    · exact Or.inr
  · next hr =>
    have hn := Rat.le_of_lt (Rat.not_le.mp hr)
    rw [Rat.zero_mul]
    exact ⟨fun _ => hp, fun _ => Or.inl hn⟩

/-- The successful exact classifier bounds the full seven-slot squared
jump, expressed with the positive part so no rational square root is needed. -/
theorem within_budget (s : Maxima) {lo hi k h : Rat} (hl : 0 < lo)
    (hlo : lo ≤ h) (tag : classify s.direct s.diff lo hi k = .ok "within") :
    let excess := max 0 (max s.direct (s.diff / (h*h)) - k)
    excess * excess ≤ h :=
  (fits_iff (Rat.le_trans (Rat.le_of_lt hl) hlo)).mp
    (within_sound (diff_nonneg s) hl hlo tag)

/-- The failure is strict, including at the upper endpoint. -/
theorem above_budget (s : Maxima) {lo hi k h : Rat} (hp : 0 < h)
    (hhi : h ≤ hi) (tag : classify s.direct s.diff lo hi k = .ok "above") :
    let excess := max 0 (max s.direct (s.diff / (h*h)) - k)
    h < excess * excess := by
  have no := above_sound (diff_nonneg s) hp hhi tag
  apply Rat.not_le.mp
  intro ok
  have yes := (fits_iff (d := s.direct) (f := s.diff) (k := k) (Rat.le_of_lt hp)).mpr ok
  rw [no] at yes
  contradiction

end EMKG.Guard
