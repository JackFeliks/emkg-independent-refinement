import Iteration

/-! Finite continuation from a local step relation. The only existence
hypothesis is a single successor for each state within the prescribed
radius. An estimate on every constructed prefix keeps the next step
available. No global trajectory or uniqueness assumption is needed. -/
noncomputable section
namespace EMKG.Full.PositiveStep

theorem prefix_exists {X : Type} (E F : ℕ → X → ℝ) (S : ℕ → X → X → Prop)
    (x₀ : X) (N : ℕ) {c B D k A P m τ t r : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) (hk : 0 ≤ k) (hA : 0 ≤ A)
    (hP : 0 ≤ P) (hm : 0 < m) (hτ : 0 ≤ τ)
    (small : k*(D/c + D*P) ≤ 1/2) (time : (N:ℝ)*k ≤ t)
    (tiny : (rmsFactor c B D A P t * τ)^2 * m ≤ r)
    (nn : ∀ i x, 0 ≤ F i x)
    (lower : c * F 0 x₀ ≤ E 0 x₀) (upper : E 0 x₀ ≤ B * F 0 x₀)
    (initial : F 0 x₀ ≤ A*m*τ^2)
    (step : ∀ i < N, ∀ x, F i x ≤ r → ∃ y, S i x y ∧
      c * F (i+1) y ≤ E (i+1) y ∧
      E (i+1) y - E i x ≤ k*D*(F i x + F (i+1) y + P*m*τ^2)) :
    ∃ x : ℕ → X, x 0 = x₀ ∧ (∀ i < N, S i (x i) (x (i+1))) ∧
      ∀ i ≤ N, Real.sqrt (F i (x i) / m) ≤ rmsFactor c B D A P t * τ := by
  let Good (i : ℕ) (x y : X) : Prop :=
    S i x y ∧ c * F (i+1) y ≤ E (i+1) y ∧
      E (i+1) y - E i x ≤ k*D*(F i x + F (i+1) y + P*m*τ^2)
  have estimate (j : ℕ) (hj : j ≤ N) (x : ℕ → X) (hx : x 0 = x₀)
      (hs : ∀ i < j, Good i (x i) (x (i+1))) :
      ∀ i ≤ j, Real.sqrt (F i (x i) / m) ≤ rmsFactor c B D A P t * τ := by
    have tj : (j:ℝ)*k ≤ t :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hk).trans time
    refine iterate_rms_all (E := fun i => E i (x i)) (F := fun i => F i (x i))
      hc hB hD hk hA hP hm hτ small tj (fun i _ => nn i (x i)) ?_
      (by rw [hx]; exact upper) (by rw [hx]; exact initial) (fun i hi => (hs i hi).2.2)
    rintro (_|i) hi
    · rw [hx]
      exact lower
    · exact (hs i hi).2.1
  have build : ∀ j ≤ N, ∃ x : ℕ → X, x 0 = x₀ ∧ ∀ i < j, Good i (x i) (x (i+1)) := by
    intro j hj
    induction j with
    | zero => exact ⟨fun _ => x₀, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ j ih =>
      have h : j < N := hj
      obtain ⟨x,hx,hs⟩ := ih h.le
      have rms := estimate j h.le x hx hs j le_rfl
      have close : F j (x j) ≤ r :=
        ((div_le_iff₀ hm).mp (Real.sqrt_le_iff.mp rms).2).trans tiny
      obtain ⟨y,hy⟩ := step j h (x j) close
      let z (i : ℕ) := if i ≤ j then x i else y
      have old (i : ℕ) (hi : i ≤ j) : z i = x i := if_pos hi
      refine ⟨z, (old 0 (Nat.zero_le _)).trans hx, ?_⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [old i hlt.le, old (i+1) hlt]
        exact hs i hlt
      · rw [old i le_rfl, show z (i+1) = y from if_neg (Nat.not_succ_le_self i)]
        exact hy
  obtain ⟨x,hx,hs⟩ := build N le_rfl
  exact ⟨x,hx,fun i hi => (hs i hi).1,estimate N le_rfl x hx hs⟩

#print axioms prefix_exists
end EMKG.Full.PositiveStep
