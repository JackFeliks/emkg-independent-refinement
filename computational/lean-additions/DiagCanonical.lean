import DiagLegendre

/-! Ten-variable homogeneous canonical midpoint equations, at fixed
couplings κ=3, e=1, μ=1/2, in the unscaled variables (q,π,N,s,φ,p).
The algebra is valid at k=0 as well as for k>0. -/

noncomputable section
namespace EMKG.Branch

/-- Canonical stage equations m = z₀ + (k/2) f(m).  Thus the corresponding
endpoint 2m − z₀ solves the implicit midpoint relation.
The Lagrangian is N V lagD and the lapse force is −V scaleD. -/
structure CanonicalStage (k N : ℝ) (q π : Triple) (s φ p : ℝ) : Prop where
  metric : ∀ i, q i = 1 + k/2*(2*N*q i*cH N q π s i)
  lapse : N = 1 + k/2*(N^2*thetaD (cH N q π s) + 3*N^3*s/diagV q)
  scalar : φ = 2 + k/2*(N*p/diagV q)
  matter : p = k/2*(-N*diagV q*φ/4)
  primary : s = k/2*(-diagV q*scaleD (cH N q π s) (cR N q s) φ (cW q p))
  momentum : ∀ i, π i = -1/3 + k/2*
    (N*diagV q*lagD (cH N q π s) (cR N q s) φ (cW q p)/(2*q i) -
      2*N*π i*cH N q π s i)

def CanonicalDiagonal (k N : ℝ) (q : Triple) : Prop :=
  1/2 < N ∧ (∀ i, 1/2 < q i) ∧ ∃ π s φ p, CanonicalStage k N q π s φ p

private theorem eq_scale {a b c d t : ℝ} (ht : t ≠ 0) (e : t*(a-b) = c-d) :
    (a = b ↔ c = d) := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := c), ← e, mul_eq_zero]
  simp [ht]

theorem canonical_stage_iff {k N : ℝ} {q π : Triple} {s φ p : ℝ}
    (hn : 1/2 < N) (hq : ∀ i, 1/2 < q i) :
    CanonicalStage k N q π s φ p ↔
      DStage (k*N/2) N q (cH N q π s) (cR N q s) φ (cW q p) := by
  have hN : 0 < N := by linarith
  have hv := diagV_pos hq
  have e₁ (i) : q i = 1 + k/2*(2*N*q i*cH N q π s i) ↔
      1 - 1/q i = 2*(k*N/2)*cH N q π s i := by
    have hi : 0 < q i := by linarith [hq i]
    apply eq_scale (t := 1/q i) (by positivity)
    field_simp
    ring
  have e₂ : N = 1 + k/2*(N^2*thetaD (cH N q π s)+3*N^3*s/diagV q) ↔
      1 - 1/N = k*N/2*(thetaD (cH N q π s)+cR N q s) := by
    apply eq_scale (t := 1/N) (by positivity)
    unfold cR
    field_simp
    ring
  have e₃ : φ = 2 + k/2*(N*p/diagV q) ↔ φ = 2 + k*N/2*cW q p := by
    unfold cW
    ring_nf
  have e₄ : p = k/2*(-N*diagV q*φ/4) ↔ cW q p = -(k*N/2)*φ/4 := by
    apply eq_scale (t := 1/diagV q) (by positivity)
    unfold cW
    field_simp
  have e₅ (A : ℝ) : s = k/2*(-diagV q*A) ↔ cR N q s/3 = -(k*N/2)*A := by
    apply eq_scale (t := N/diagV q) (by positivity)
    unfold cR
    field_simp
  have e₆ (i) (L : ℝ) :
      π i = -1/3 + k/2*(N*diagV q*L/(2*q i) - 2*N*π i*cH N q π s i) ↔
      momD (cH N q π s) (cR N q s) i * (1+2*(k*N/2)*cH N q π s i) +
        q i/(3*diagV q) = k*N/2*L/2 := by
    have hi : 0 < q i := by linarith [hq i]
    rw [cH_momentum]
    apply eq_scale (t := q i/diagV q) (by positivity)
    field_simp
    ring
  constructor
  · intro a
    exact ⟨fun i => (e₁ i).mp (a.metric i), e₂.mp a.lapse, e₃.mp a.scalar,
      e₄.mp a.matter, (e₅ _).mp a.primary, fun i => (e₆ i _).mp (a.momentum i)⟩
  · intro a
    exact ⟨fun i => (e₁ i).mpr (a.metric i), e₂.mpr a.lapse, e₃.mpr a.scalar,
      e₄.mpr a.matter, (e₅ _).mpr a.primary, fun i => (e₆ i _).mpr (a.momentum i)⟩

theorem canonical_iff (k N : ℝ) (q : Triple) :
    CanonicalDiagonal k N q ↔ Diagonal k N q := by
  constructor
  · rintro ⟨hn,hq,π,s,φ,p,a⟩
    exact ⟨hn,hq,_,_,_,_,(canonical_stage_iff hn hq).mp a⟩
  · rintro ⟨hn,hq,H,r,φ,w,a⟩
    refine ⟨hn,hq,fromH q H r,fromR N q r,φ,diagV q*w,
      (canonical_stage_iff hn hq).mpr ?_⟩
    rw [cH_fromH hn hq, cR_fromR hn hq, cW_fromW hq]
    exact a

end EMKG.Branch
