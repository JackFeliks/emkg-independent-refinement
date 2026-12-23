import EMKG.Solver
import proofs.PiReport

/-! Certified real jump and executable binary64 residual on the successful
edges of the last guarded trial. The trial need not have completed. -/
namespace EMKG

/-- Recompute the field at the rounded midpoint from the actual endpoints. -/
def edgeResidual (x y : State) (k : Float) : State :=
  let mid := map2 x y fun u v => 0.5*u + 0.5*v
  let f := (field mid false).2.1
  map2 (map2 y x (· - ·)) f fun u v => u - k*v

private theorem edge_bind {α β} {x : Except Issue α} {f : α → Except Issue β} {y : β}
    (h : x >>= f = Except.ok y) : ∃ a, x = Except.ok a ∧ f a = Except.ok y := by
  cases x with
  | error msg => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem edge_map {x : Except String JumpReport} {f : String → Issue} {y : JumpReport}
    (h : x.mapError f = Except.ok y) : x = Except.ok y := by
  cases x with
  | error msg => contradiction
  | ok a => cases h; rfl

theorem assess_components {x y : State} {kn kd : ℕ} {c : Check}
    (h : assess x y kn kd = .ok c) :
    x.size = y.size ∧ jump x y kn kd = .ok c.guard ∧
    ∃ k, Guard.diagnostic kn kd = .ok k ∧
      c.residual = linf (edgeResidual x y k) ∧ c.target = tolerance (x.size / 22) k := by
  unfold assess at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i good
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at good
    refine ⟨good.1.1, ?_⟩
    simp only [pure_bind] at h
    cases hk : Guard.diagnostic kn kd with
    | error msg =>
      rw [hk] at h
      contradiction
    | ok k =>
      rw [hk] at h
      dsimp only at h
      split at h
      · contradiction
      · obtain ⟨_, _, h⟩ := edge_bind h
        split at h
        · contradiction
        · obtain ⟨_, success, h⟩ := edge_bind h
          cases h
          exact ⟨edge_map success, k, rfl, rfl, rfl⟩

/-- A floating predicate. This is the norm of the rounded endpoint equation,
not the residual internal to a Newton iteration. -/
def ResidualPassed (kn kd : ℕ) (x y : State) : Prop :=
  ∃ k, Guard.diagnostic kn kd = .ok k ∧
    let norm := linf (edgeResidual x y k)
    let tol := tolerance (x.size / 22) k
    norm.isFinite = true ∧ tol.isFinite = true ∧ norm ≤ tol

/-- A real inequality for the seven integer maxima of these endpoints. -/
def RealJumpPassed (kn kd : ℕ) (x y : State) : Prop :=
  ∃ s, Guard.maxima x y = .ok s ∧ 0 < x.size / 22 ∧ 0 < kn ∧ 0 < kd ∧
    Guard.sevenJump s (Guard.meshReal (x.size / 22)) ≤
      Guard.realBudget (x.size / 22) (kn / (kd : ℚ))

theorem CheckedEdge.sound {kn kd : ℕ} {x y : State} (h : CheckedEdge kn kd x y) :
    x.size = y.size ∧ ResidualPassed kn kd x y ∧ RealJumpPassed kn kd x y := by
  obtain ⟨c, assessed, accepted⟩ := h
  obtain ⟨size, success, k, hk, hr, ht⟩ := assess_components assessed
  simp only [Check.accept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at accepted
  refine ⟨size, ⟨k, hk, ?_⟩, ?_⟩
  · dsimp only
    rw [← hr, ← ht]
    exact ⟨accepted.1.1.1, accepted.1.1.2, accepted.1.2⟩
  · obtain ⟨s, hs, hn, hkn, hkd, verdict⟩ := Guard.jump_real success
    refine ⟨s, hs, hn, hkn, hkd, ?_⟩
    rcases verdict with ok | above
    · exact ok.2
    · exact False.elim ((by decide : "within" ≠ "above") (accepted.2.symm.trans above.1))

/-- Each position through the endpoint has the seed's dimensions and
each edge before the endpoint passes both checks. No array is needed. -/
def CertifiedSequence (kn kd : ℕ) (seed : State) (steps : ℕ) (last : State) : Prop :=
  ∃ p : ℕ → State, p 0 = seed ∧ p steps = last ∧
    (∀ i, i ≤ steps → (p i).size = seed.size) ∧
    ∀ i, i < steps → CheckedEdge kn kd (p i) (p (i+1)) ∧
      ResidualPassed kn kd (p i) (p (i+1)) ∧ RealJumpPassed kn kd (p i) (p (i+1))

theorem Trace.certified {kn kd : ℕ} {seed : State} {steps : ℕ} {last : State}
    (h : Trace true kn kd seed steps last) :
    CertifiedSequence kn kd seed steps last := by
  induction h with
  | start =>
    exact ⟨fun _ => seed, rfl, rfl, fun _ _ => rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | @next i x y _ chk ih =>
    obtain ⟨p, start, last, dims, edges⟩ := ih
    have checked := chk rfl
    obtain ⟨same, residual, real⟩ := checked.sound
    let q := fun j => if j ≤ i then p j else y
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · simpa only [q, if_pos (Nat.zero_le i)] using start
    · exact if_neg (Nat.not_succ_le_self i)
    · intro j hj
      dsimp only [q]
      split
      · next hji => exact dims j hji
      · exact same.symm.trans (last ▸ dims i le_rfl)
    · intro j hj
      by_cases hji : j < i
      · simpa only [q, if_pos hji.le, if_pos (Nat.succ_le_of_lt hji)] using edges j hji
      · have heq : j = i := by omega
        subst j
        dsimp only [q]
        rw [if_pos le_rfl, if_neg (Nat.not_succ_le_self i), last]
        exact ⟨checked, residual, real⟩

/-- This specializes to the solver's actual result type. Even when a later
trial edge fails, only its completed prefix is certified. After retries
the denominator is td times the final grid count. -/
theorem Result.certified {tn td : ℕ} {seed : State} (r : Result true tn td seed) :
    CertifiedSequence tn (td * r.N) seed r.final.steps r.final.x :=
  r.final.valid.certified

end EMKG
