import proofs.Tube
import EMKG.Enclose

/-! Transport the actual Boolean report predicate to real bounds. The
nominal residual and the derivative enclosure remain explicit assumptions. -/
noncomputable section
namespace EMKG.Enclose.Tube
open EMKG.Propagate EMKG.Weighted

variable {n : ℕ}
local notation "V" => Fin n → ℝ

def widths (d : Array Nat) (i : Fin n) : ℝ := (d[i.val]! : ℝ) / dyadicScale

theorem passed (u : Tube) (h : u.passes = true) :
    u.jumpSq ≤ u.budgetSq ∧ 0 < u.radii.size ∧
    u.image.size = u.radii.size ∧ u.base.size = u.radii.size ∧
    u.tangent.size = u.radii.size ∧
    ∀ i < u.radii.size, u.base[i]! + u.tangent[i]! = u.image[i]! ∧
      u.image[i]! < u.radii[i]! := by
  simp only [Tube.passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hj, hp⟩, hi⟩, hb⟩, ht⟩, hall⟩ := h
  refine ⟨hj, hp, hi, hb, ht, ?_⟩
  intro i hlt
  have hi := hall i (by simpa using hlt)
  rw [Array.getElem_range] at hi
  exact hi

theorem real_bounds (u : Tube) (h : u.passes = true) (hn : u.radii.size = n) :
    (widths u.image : V) = widths u.base + widths u.tangent ∧
    ∀ i : Fin n, 0 < widths u.radii i ∧
      widths u.base i + widths u.tangent i < widths u.radii i := by
  have pos : (0:ℝ) < dyadicScale := by unfold dyadicScale; positivity
  have each (i : Fin n) := (passed u h).2.2.2.2.2 i.val (by rw [hn]; exact i.isLt)
  constructor
  · funext i
    rw [Pi.add_apply, widths, widths, widths, ← (each i).1, Nat.cast_add, add_div]
  intro i
  have lt := (each i).2
  constructor
  · exact div_pos (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) lt) pos
  · rw [widths, widths, widths, ← add_div, ← Nat.cast_add, (each i).1]
    exact (div_lt_div_iff_of_pos_right pos).mpr (by exact_mod_cast lt)

/-- A successful report becomes an analytic certificate given the two
enclosure claims about the field. The shape premise fixes the physical dimension. -/
theorem certificate (u : Tube) (h : u.passes = true) (hn : u.radii.size = n)
    (incoming : {d : Array Nat // d.size = n}) (f : (V) → (V)) (a c : V) (k : ℝ)
    (res : ∀ i, |c i - a i - k * f (mid a c) i| ≤ widths u.base i - widths incoming.val i)
    (df : (V) → Fin n → (V) →L[ℝ] ℝ)
    (hd : ∀ z ∈ mids a c (widths incoming.val) (widths u.radii),
      ∀ i, HasFDerivAt (fun p => f p i) (df z i) z)
    (bound : ∀ z ∈ mids a c (widths incoming.val) (widths u.radii), ∀ w : V,
      (∀ j, |w j| ≤ widths incoming.val j + widths u.radii j) →
      ∀ i, |k * df z i w| / 2 ≤ widths u.tangent i) :
    (widths u.image : V) = widths u.base + widths u.tangent ∧
    EMKG.Weighted.Certificate f a c (widths incoming.val) (widths u.radii)
      (widths u.base) (widths u.tangent) k := by
  obtain ⟨carry, b⟩ := real_bounds u h hn
  exact ⟨carry, fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    fun i => (b i).1, res, variation_of_directional _ _ _ _ _ _ _ df hd bound, fun i => (b i).2⟩

end EMKG.Enclose.Tube
