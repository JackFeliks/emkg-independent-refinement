import DiagFactor
import DiagReduction

noncomputable section
namespace EMKG.Branch

theorem DStage.iso {x N q H r φ w} (a : DStage x N q H r φ w)
    (hx : 0 < x) (hq : ∀ i, 1/2 < q i) (hs : ∀ i j, q i = q j) :
    F x (1-1/N) (1-1/q 0) = 0 ∧ G x (1-1/N) (1-1/q 0) = 0 := by
  let d := 1-1/N
  let b := 1-1/q 0
  have he : H = isoH x b := by
    funext i
    change H i = (1-1/q 0)/(2*x)
    rw [← hs i 0, a.metric i]
    field_simp
  have hr : r = isoR x d b := by
    unfold isoR
    rw [eq_div_iff hx.ne']
    have hh := a.lapse
    rw [he] at hh
    change d = x * (b/(2*x) + b/(2*x) + b/(2*x) + r) at hh
    have hc : x * (b/(2*x) + b/(2*x) + b/(2*x) + r) = 3*b/2 + r*x := by
      field_simp
      ring
    linear_combination -hh - hc
  have hp : φ = isoPhi x := by
    have hf := a.scalar
    rw [a.matter] at hf
    apply (eq_div_iff (by positivity : 1 + x^2/4 ≠ 0)).2
    linear_combination hf
  have hw : w = isoW x := by rw [a.matter, hp]; rfl
  have hf : F x d b = 0 := by
    rw [primary_reduction _ _ _ hx, ← he, ← hr, ← hp, ← hw, a.primary]
    ring
  refine ⟨hf, ?_⟩
  change G x d b = 0
  rw [momentum_reduction _ _ _ hx 0, hf, ← he, ← hr, ← hp, ← hw,
    ← volume_reduction q b hq hs rfl 0, a.momentum]
  ring

theorem diagonal_iso {k N q} (hk : 0 < k) (h : Diagonal k N q) (hs : ∀ i j, q i = q j) :
    Iso k N (1 - 1/q 0) := by
  rcases h with ⟨hn,hq,H,r,φ,w,a⟩
  have hp : 0 < N := by linarith
  exact a.iso (by positivity) hq hs

theorem iso_diagonal {k N b : ℝ} (hk : 0 < k) (hn : 1/2 < N)
    (hl : -1 < b) (hu : b < 1) (h : Iso k N b) :
    Diagonal k N (fun _ => 1/(1-b)) := by
  let q : Triple := fun _ => 1/(1-b)
  let d := 1-1/N
  let x := k*N/2
  have hp : 0 < N := by linarith
  have hx : 0 < x := by unfold x; positivity
  have hc : 0 < 1-b := by linarith
  have hq (i) : 1/2 < q i := by
    apply (lt_div_iff₀ hc).2
    linarith
  have hb (i) : b = 1 - 1/q i := by
    unfold q
    field_simp
    ring
  have hf : F x d b = 0 := h.1
  have hg : G x d b = 0 := h.2
  refine ⟨hn,hq,isoH x b,isoR x d b,isoPhi x,isoW x,?_,?_,?_,?_,?_,?_⟩
  · intro i
    change 1 - 1/q i = 2*x*(b/(2*x))
    rw [← hb i]
    field_simp
  · change d = x*(thetaD (isoH x b) + isoR x d b)
    dsimp [thetaD, isoH, isoR]
    field_simp
    ring
  · change isoPhi x = 2+x*isoW x
    dsimp [isoW,isoPhi]
    have hS : 0 < 1+x^2/4 := by positivity
    field_simp
    ring
  · rfl
  · rw [primary_reduction x d b hx] at hf
    have h0 := (mul_eq_zero.mp hf).resolve_left (by positivity)
    change isoR x d b / 3 = -x * _
    linear_combination h0
  · intro i
    rw [momentum_reduction x d b hx i, hf, zero_div, add_zero,
      ← volume_reduction q b hq (fun _ _ => rfl) (hb 0) i] at hg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (by positivity))

end EMKG.Branch
