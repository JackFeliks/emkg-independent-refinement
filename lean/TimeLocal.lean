import TimePower
import TimeStage
import Iteration

/-! Local data on all trial stages of a smooth projected path. No numerical
trajectory is included. Only the velocity in a weaker space is bounded. -/
noncomputable section
namespace EMKG.TimeRef
open EMKG.Full.PositiveStep
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

def avg (u v : E) := (1/2:ℝ) • (u+v)

def rate (C L A : ℝ) : ℝ := L+C*A+C*C

theorem rate_nonneg {C L A : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L) (ha : 0 ≤ A) :
    0 ≤ rate C L A := by unfold rate; positivity

/-- Conditions concern a tube around the reference. The weak observation
and the metric may depend on the auxiliary spatial resolution. -/
structure Tube (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (N : ℕ) (k c C L A r : ℝ) : Prop where
  node : ∀ i ≤ N, ∀ e : E, ‖e‖ ≤ 3*r → c*‖e‖^2 ≤ M (y i+e) e e
  stage : ∀ i < N, ∀ z : E, ‖z‖ ≤ r →
    let a := avg (y i) (y (i+1))
    let w := a+z
    c*‖z‖^2 ≤ M w z z ∧
    (∀ v, M w z v ≤ C*‖z‖*‖v‖) ∧
    (∀ u v, M w u v = M w v u) ∧
    M w z (F w-F a) ≤ L*‖z‖^2 ∧
    ‖weak (F w)‖ ≤ C ∧
    (∀ v : E, ‖weak (v-w)‖ ≤ k*C → ∀ e : E,
      |M v e e - M w e e| ≤ C*‖weak (v-w)‖*‖e‖^2)
  cont : ∀ i < N, ContinuousOn (fun z => F (avg (y i) (y (i+1))+z)) (Metric.closedBall 0 r)
  residual : ∀ i < N,
    ‖F (avg (y i) (y (i+1))) - k⁻¹ • (y (i+1)-y i)‖ ≤ A*k^2

theorem drift (M : E → Form E) (weak : E →ₗ[ℝ] W) {k C L A : ℝ}
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 ≤ A)
    {w v f : E} (speed : ‖weak f‖ ≤ C)
    (lip : ∀ u : E, ‖weak (u-w)‖ ≤ k*C → ∀ e : E,
       |M u e e-M w e e| ≤ C*‖weak (u-w)‖*‖e‖^2)
    (eq : v-w = (k/2) • f ∨ v-w = -((k/2) • f)) (e : E) :
    |M v e e-M w e e| ≤ k*rate C L A*‖e‖^2 := by
  have sm : ‖weak (v-w)‖ ≤ k*C := by
    have est : ‖weak ((k/2) • f)‖ ≤ k*C := by
      rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ k/2)]
      linarith only [mul_le_mul_of_nonneg_left speed hk, mul_nonneg hk hC]
    rcases eq with eq | eq
    · rwa [eq]
    · rwa [eq,map_neg,norm_neg]
  refine (lip v sm e).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left sm hC, mul_nonneg hk hL,
    mul_nonneg hk (mul_nonneg hC hA)]

theorem local_step {F : E → E} {M : E → Form E} {weak : E →ₗ[ℝ] W}
    {y : ℕ → E} {N i : ℕ} {k c C L A r : ℝ}
    (fp : HasBallFP E) (data : Tube F M weak y N k c C L A r)
    (hi : i < N) (hk : 0 < k) (hc : 0 < c) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hr : 0 < r)
    (p : E) (hp : ‖p‖ ≤ r)
    (small : C*r*‖p‖ + k/2*(rate C L A*(r^2+(k^2)^2)) < c*r^2) :
    ∃ q : E, (y (i+1)+q)-(y i+p) = k • F (avg (y i+p) (y (i+1)+q)) ∧
      c*‖q‖^2 ≤ M (y (i+1)+q) q q ∧
      M (y (i+1)+q) q q - M (y i+p) p p ≤
        k*(2*rate C L A)*(‖p‖^2+‖q‖^2+(k^2)^2) := by
  let a := avg (y i) (y (i+1))
  let d := k⁻¹ • (y (i+1)-y i)
  let g := fun z => F (a+z)-d
  let B := fun z => M (a+z)
  have hD := rate_nonneg hC hL hA
  have pow (z : E) (hz : ‖z‖ ≤ r) : B z z (g z) ≤ rate C L A*(‖z‖^2+(k^2)^2) := by
    obtain ⟨_,upper,_,os,_,_⟩ := data.stage i hi z hz
    have bd := stage_power (B z) z (F (a+z)-F a) (F a-d)
      hC hL hA (sq_nonneg k) upper os (data.residual i hi)
    rw [sub_add_sub_cancel] at bd
    exact bd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg hC hC)) (by positivity))
  obtain ⟨z,hz,fix⟩ := solve_stage fp g B p hc hC hD hr hk.le (sq_nonneg k)
    ((data.cont i hi).sub continuousOn_const)
    (fun z hz => (data.stage i hi z hz).1)
    (fun z hz => (data.stage i hi z hz).2.1) pow small
  let q := p+k • g z
  have dq : q-p = k • g z := add_sub_cancel_left _ _
  have mid : z = (1/2:ℝ) • (p+q) := by
    calc
      _ = p+(k/2) • g z := fix
      _ = _ := by unfold q; module
  have close : ‖q‖ ≤ 3*r := by
    have eq : q = (2:ℝ) • z - p := by rw [mid]; module
    rw [eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hz,hp]
  have trueMid : avg (y i+p) (y (i+1)+q) = a+z := by
    rw [mid]; unfold a avg; module
  have step : (y (i+1)+q)-(y i+p) = k • F (a+z) := by
    have kd : k • d = y (i+1)-y i := smul_inv_smul₀ hk.ne' _
    calc
      _ = (y (i+1)-y i)+(q-p) := by abel
      _ = _ := by rw [dq,← kd]; unfold g; module
  have left : y i+p-(a+z) = -((k/2) • F (a+z)) := by
    rw [show (k/2) • F (a+z) = (1/2:ℝ) • (k • F (a+z)) by module,← step,← trueMid]
    unfold avg; module
  have right : y (i+1)+q-(a+z) = (k/2) • F (a+z) := by
    rw [show (k/2) • F (a+z) = (1/2:ℝ) • (k • F (a+z)) by module,← step,← trueMid]
    unfold avg; module
  obtain ⟨_,_,sym,_,speed,lip⟩ := data.stage i hi z hz
  have dl := drift M weak hk.le hC hL hA speed lip (Or.inr left) p
  have dr := drift M weak hk.le hC hL hA speed lip (Or.inl right) q
  refine ⟨q,by rw [trueMid]; exact step,data.node (i+1) hi q close,?_⟩
  apply moving_step (B z) p q z (g z) hk.le hD sym mid dq (pow z hz) _ (abs_le.mp dr).2
  rw [← neg_sub]
  exact neg_le_abs _ |>.trans dl

#print axioms drift
#print axioms local_step
end EMKG.TimeRef
