import proofs.TraceReal

#print axioms EMKG.assess_components
#print axioms EMKG.CheckedEdge.sound
#print axioms EMKG.Trace.certified
#print axioms EMKG.Result.certified

open EMKG

/-- Pin the public conclusion independently of the names of the helper predicates. -/
example {tn td : ℕ} {seed : State} (r : Result true tn td seed) :
    ∃ p : ℕ → State, p 0 = seed ∧ p r.final.steps = r.final.x ∧
      (∀ i, i ≤ r.final.steps → (p i).size = seed.size) ∧
      ∀ i, i < r.final.steps →
        let x := p i
        let y := p (i+1)
        let kd := td * r.N
        let n := x.size / 22
        CheckedEdge tn kd x y ∧
        (∃ k, Guard.diagnostic tn kd = .ok k ∧
          let mid := map2 x y fun u v => 0.5*u + 0.5*v
          let f := (field mid false).2.1
          let res := linf (map2 (map2 y x (· - ·)) f fun u v => u - k*v)
          let tol := tolerance n k
          res.isFinite = true ∧ tol.isFinite = true ∧ res ≤ tol) ∧
        (∃ s, Guard.maxima x y = .ok s ∧ 0 < n ∧ 0 < tn ∧ 0 < kd ∧
          Guard.sevenJump s (2 * Real.pi / n) ≤
            Real.sqrt (Real.sqrt (2 * Real.pi / n) + ((tn / (kd : ℚ) : ℚ) : ℝ))) :=
  r.certified
