import SpeedPicard

/- Local validation around computed endpoints with propagated input error. -/
noncomputable section
namespace Validation
open Metric Set
open scoped NNReal
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem enclosure {E : Type} [MetricSpace E] [CompleteSpace E]
    (F : E → E) (y : E) (q : ℝ≥0) (r d b e : ℝ)
    (qr : (q : ℝ) < 1) (hr : 0 ≤ r)
    (lip : LipschitzOnWith q F (closedBall y r))
    (res : dist (F y) y ≤ d + b * e)
    (inc : d + b * e + q * r ≤ r) :
    ∃ z ∈ closedBall y r, F z = z ∧ dist z y ≤ (d + b * e) / (1 - q) ∧
      ∀ w ∈ closedBall y r, F w = w → w = z := by
  have cy : y ∈ closedBall y r := mem_closedBall_self hr
  have maps : MapsTo F (closedBall y r) (closedBall y r) := by
    intro w hw
    rw [mem_closedBall]
    have a := lip.dist_le_mul w hw y cy
    have g := mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) q.coe_nonneg
    linarith only [dist_triangle (F w) (F y) y, a, g, res, inc]
  obtain ⟨z,hz,hf,_⟩ := ContractingWith.exists_fixedPoint' (f:=F)
    (K:=q) (s:=closedBall y r) isClosed_closedBall.isComplete maps ⟨qr,lipschitzWith_iff_dist_le_mul.mpr (fun u v => lip.dist_le_mul u.val u.property v.val v.property)⟩ cy (edist_ne_top _ _)
  have fz : F z = z := hf.eq
  refine ⟨z,hz,fz,?_,?_⟩
  · have a := lip.dist_le_mul z hz y cy
    rw [fz] at a
    apply (le_div_iff₀ (by linarith : 0 < 1 - (q : ℝ))).mpr
    linarith only [dist_triangle z (F y) y, a, res]
  · intro w hw fw
    have a := lip.dist_le_mul w hw z hz
    rw [fw,fz] at a
    by_contra ne
    exact (not_lt.mpr a) (by simpa using
      mul_lt_mul_of_pos_right qr (dist_pos.mpr ne))

open EMKG.Full EMKG.Full.PositiveStep EMKG.Full.Selector
open EMKG.Full.Geometry EMKG.Full.Geometry.Charged EMKG.Full.Geometry.Charged.Jets.Cauchy
open EMKG.Full.Algebra
open Repair.Midpoint (mid)

theorem validated_step {n N : ℕ} (κ e μ T : ℝ)
    (x a y : Phase (Grid n)) (P : Phase (Grid n) → Phase (Grid n))
    (q : ℝ≥0) (r d b err A B : ℝ)
    (qr : (q : ℝ) < 1) (hr : 0 ≤ r)
    (input : jump (moves n) (spacing n) x a ≤ A)
    (buffer : jump (moves n) (spacing n) a y + A + B ≤ budget n (T/N))
    (output : ∀ z ∈ closedBall y r, jump (moves n) (spacing n) y z ≤ B)
    (fd : ∀ z ∈ closedBall y r, DifferentiableAt ℝ
      (EMKG.Full.H (moves n) (spacing n) κ e μ) (mid z x))
    (root : ∀ z ∈ closedBall y r, P z = z →
      z-x = (T/N) • rhs (moves n) (spacing n) κ e μ (mid z x))
    (lip : LipschitzOnWith q P (closedBall y r))
    (res : dist (P y) y ≤ d + b * err)
    (inc : d + b * err + q * r ≤ r) :
    ∃ z ∈ closedBall y r, Accept κ e μ T n N x z ∧
      dist z y ≤ (d+b*err)/(1-q) := by
  obtain ⟨z,hz,hf,herr,_⟩ := enclosure P y q r d b err qr hr lip res inc
  refine ⟨z,hz,⟨⟨_,root z hz hf,PreQ.canonical_grid (fd z hz)⟩,?_⟩,herr⟩
  have g := jump_triangle (moves n) (spacing n) x a z
  have j := jump_triangle (moves n) (spacing n) a y z
  linarith only [g,j,input,buffer,output z hz]

theorem chain {E : Type} (R : ℕ → E → E → Prop) (tube : ℕ → E → Prop)
    (m : ℕ) (seed : E) (init : tube 0 seed)
    (advance : ∀ i < m, ∀ x, tube i x → ∃ y, R i x y ∧ tube (i+1) y) :
    ∃ x : ℕ → E, x 0 = seed ∧ (∀ i ≤ m, tube i (x i)) ∧ ∀ i < m, R i (x i) (x (i+1)) := by
  classical
  let next (i : ℕ) (x : E) : E :=
    if h : ∃ y, R i x y ∧ tube (i+1) y then h.choose else x
  let x (i : ℕ) : E := Nat.rec (motive:=fun _ => E) seed next i
  have step (i : ℕ) (hi : i < m) (t : tube i (x i)) :
      R i (x i) (x (i+1)) ∧ tube (i+1) (x (i+1)) := by
    have h := advance i hi _ t
    change R i (x i) (next i (x i)) ∧ tube (i+1) (next i (x i))
    rw [show next i (x i) = h.choose by unfold next; rw [dif_pos h]]
    exact h.choose_spec
  have all (i : ℕ) (hi : i ≤ m) : tube i (x i) := by
    induction i with
    | zero => exact init
    | succ i ih => exact (step i hi (ih (Nat.le_of_succ_le hi))).2
  exact ⟨x,rfl,all,fun i hi => (step i hi (all i hi.le)).1⟩

#print axioms enclosure
#print axioms validated_step
#print axioms chain
end Validation

noncomputable section
namespace Validation
open Metric Set EMKG.Full EMKG.Full.PositiveStep EMKG.Full.Selector
open EMKG.Full.Geometry EMKG.Full.Geometry.Charged EMKG.Full.Geometry.Charged.Jets.Cauchy
open EMKG.Full.Algebra
open Repair.Midpoint (mid)
open scoped NNReal
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {n N : ℕ} {E : Type} [MetricSpace E] [CompleteSpace E]

/-- A chart can rescale individual component radii. The residual is
    preconditioned in phase coordinates, then transported to that chart. -/
def correction (κ e μ T : ℝ) (N : ℕ) (x : Phase (Grid n))
    (φ : E ≃ Phase (Grid n)) (A : Phase (Grid n) → Phase (Grid n)) (u : E) : E :=
  φ.symm (φ u - A (φ u - x - (T/N) • rhs (moves n) (spacing n) κ e μ (mid (φ u) x)))

theorem chart_step (κ e μ T : ℝ) (x : Phase (Grid n)) (φ : E ≃ Phase (Grid n))
    (A : Phase (Grid n) → Phase (Grid n)) (inj : Function.Injective A) (zero : A 0 = 0)
    (y : E) (q : ℝ≥0) (r d b err B : ℝ)
    (qr : (q : ℝ) < 1) (hr : 0 ≤ r)
    (buffer : jump (moves n) (spacing n) x (φ y) + B ≤ budget n (T/N))
    (output : ∀ z ∈ closedBall y r, jump (moves n) (spacing n) (φ y) (φ z) ≤ B)
    (fd : ∀ z ∈ closedBall y r, DifferentiableAt ℝ
      (EMKG.Full.H (moves n) (spacing n) κ e μ) (mid (φ z) x))
    (lip : LipschitzOnWith q (correction κ e μ T N x φ A) (closedBall y r))
    (res : dist (correction κ e μ T N x φ A y) y ≤ d + b * err)
    (inc : d + b * err + q * r ≤ r) :
    ∃ z ∈ closedBall y r, Accept κ e μ T n N x (φ z) ∧
      dist z y ≤ (d+b*err)/(1-q) := by
  obtain ⟨z,hz,hf,herr,_⟩ := enclosure _ y q r d b err qr hr lip res inc
  have eq := congrArg φ hf
  unfold correction at eq
  rw [Equiv.apply_symm_apply] at eq
  have root : φ z - x = (T/N) • rhs (moves n) (spacing n) κ e μ (mid (φ z) x) := by
    apply sub_eq_zero.mp
    apply inj
    rw [zero]
    exact sub_eq_self.mp eq
  refine ⟨z,hz,⟨⟨_,root,PreQ.canonical_grid (fd z hz)⟩,?_⟩,herr⟩
  exact (jump_triangle _ _ x (φ y) _).trans ((add_le_add le_rfl (output z hz)).trans buffer)

theorem accepted_chain (κ e μ T : ℝ) (seed : Seed) (tube : ℕ → Phase (Grid n) → Prop)
    (init : tube 0 (seed n))
    (advance : ∀ i < N, ∀ x, tube i x → ∃ z, Accept κ e μ T n N x z ∧ tube (i+1) z) :
    ∃ x, Accepted κ e μ T n N seed N x ∧ ∀ i ≤ N, tube i (x i) := by
  obtain ⟨x,h0,ht,hs⟩ := chain (fun _ => Accept κ e μ T n N) tube N (seed n) init advance
  exact ⟨x,⟨h0,hs⟩,ht⟩

#print axioms chart_step
#print axioms accepted_chain
end Validation

noncomputable section
namespace Validation
open EMKG.Full EMKG.Full.PositiveStep EMKG.Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- Scalar majorant for the relative energy divided by coercivity.
    The gain is evaluated separately at each step. -/
def majorant (c D init : ℝ) (k M : ℕ → ℝ) : ℕ → ℝ
  | 0 => init
  | i+1 => ((c+k i*D)*majorant c D init k M i + k i*D*M i)/(c-k i*D)

theorem propagate {m : ℕ} (c D init : ℝ) (k M E F : ℕ → ℝ)
    (hc : 0 < c) (hd : 0 ≤ D) (start : E 0 ≤ c * init)
    (lower : ∀ i ≤ m, c * F i ≤ E i)
    (steps : ∀ i < m, 0 ≤ k i ∧ k i * D < c ∧
        E (i+1) - E i ≤ k i * D * (F i + F (i+1) + M i)) :
    ∀ i ≤ m, F i ≤ majorant c D init k M i := by
  have bound (i : ℕ) (hi : i ≤ m) : E i ≤ c * majorant c D init k M i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      obtain ⟨hk,small,cost⟩ := steps i hi
      have prev := ih (Nat.le_of_succ_le hi)
      have p := lower i (Nat.le_of_succ_le hi)
      have f := lower (i+1) hi
      have d := mul_nonneg hk hd
      rw [majorant,← mul_div_assoc]
      apply (le_div_iff₀ (sub_pos.mpr small)).mpr
      linarith only [mul_le_mul_of_nonneg_left cost hc.le,
        mul_le_mul_of_nonneg_left p d, mul_le_mul_of_nonneg_left f d,
        mul_le_mul_of_nonneg_left prev (add_nonneg hc.le d)]
  exact fun i hi => (mul_le_mul_iff_right₀ hc).mp ((lower i hi).trans (bound i hi))

/-- Same grid and region for all steps. Existence of the exact trajectory
    and the comparison hypotheses remain separate requirements. -/
theorem variable_energy (U : Region) (κ e μ L : ℝ)
    (hk : κ ≠ 0) (he : e ≠ 0) (hl : 0 ≤ L)
    (hp : ∀ X ∈ U.chart, (EMKG.Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η c B D : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h : ℝ) (m : ℕ) (k M : ℕ → ℝ)
      (x u : ℕ → Phase I), |h| ≤ η → h ≠ 0 → Commuting T →
      (∀ i ≤ m, Inside T h U (x i) ∧ Inside T h U (u i)) →
      (∀ i < m, 0 ≤ k i ∧ k i * D < c ∧ Update T h κ e μ (k i) (x i) (x (i+1)) ∧
        Compare T h κ e μ L (k i) (M i) (u i) (u (i+1))) →
      ∀ i ≤ m, defectSq T h (x i-u i) ≤
        majorant c D (B * defectSq T h (x 0-u 0) / c) k M i := by
  obtain ⟨η,c,B,K,W,D,hη,hc,hB,hD,eqv,cost⟩ :=
    uncapped U κ e μ L hk he hp ht (Length.hamiltonian_split U κ e μ he L hl)
  refine ⟨η,c,B,D,hη,hc,hB,hD,?_⟩
  intro I inst T h m k M x u sh hh cm inside steps
  apply propagate c D _ k M (fun i => val T h κ e μ K W (x i) (u i))
    (fun i => defectSq T h (x i-u i)) hc hD
  · rw [mul_div_cancel₀ _ hc.ne']
    exact (eqv T h _ _ sh (inside 0 (Nat.zero_le _)).1 (inside 0 (Nat.zero_le _)).2).2
  · exact fun i hi => (eqv T h _ _ sh (inside i hi).1 (inside i hi).2).1
  · intro i hi
    obtain ⟨p,d,r,a⟩ := steps i hi
    exact ⟨p,d,cost T h _ _ _ _ _ _ sh hh p cm (inside i hi.le).1
      (inside (i+1) hi).1 (inside i hi.le).2 (inside (i+1) hi).2 r a⟩

#print axioms propagate
#print axioms variable_energy
end Validation
