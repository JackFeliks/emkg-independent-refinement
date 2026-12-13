import TimeNodes
import TemporalConsistency
import Pairing

/-! Continuum-in-space filtered stages. The pairing representation and
regularity constants are supplied by the application, not a velocity
defect at the averaged state or a trajectory error bound. -/
noncomputable section
namespace EMKG.TimeRef
open EMKG.Full.PositiveStep
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Symbols (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (N : ℕ) (k c C L A r : ℝ) : Prop where
  node : ∀ i ≤ N, ∀ e : E, ‖e‖ ≤ 3*r → c*‖e‖^2 ≤ M (y i+e) e e
  stage : ∀ i < N, ∀ z : E, ‖z‖ ≤ r →
    let a := avg (y i) (y (i+1))
    let w := a+z
    c*‖z‖^2 ≤ M w z z ∧
    (∀ v, M w z v ≤ C*‖z‖*‖v‖) ∧
    (∀ u v, M w u v = M w v u) ∧
    Pairing (M w) z (F w-F a) L ∧
    ‖weak (F w)‖ ≤ C ∧
    (∀ v : E, ‖weak (v-w)‖ ≤ k*C → ∀ e : E,
      |M v e e - M w e e| ≤ C*‖weak (v-w)‖*‖e‖^2)
  cont : ∀ i < N, ContinuousOn (fun z => F (avg (y i) (y (i+1))+z)) (Metric.closedBall 0 r)

structure Spectral (F : E → E) (M : E → Form E) (weak : E →ₗ[ℝ] W)
    (y : ℕ → E) (N : ℕ) (k c C L A r : ℝ) : Prop where
  symb : Symbols F M weak y N k c C L A r
  path : Consistency F y N k A

theorem Spectral.toTube {F : E → E} {M : E → Form E} {weak : E →ₗ[ℝ] W}
    {y : ℕ → E} {N : ℕ} {k c C L A r : ℝ}
    (d : Spectral F M weak y N k c C L A r) (hk : 0 < k) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    Tube F M weak y N k c C (L+2*L^2) (A+A^2+A) r := by
  refine ⟨d.symb.node,?_,d.symb.cont,consistency_bound hk hA d.path⟩
  intro i hi z hz
  obtain ⟨lower,upper,sym,rep,speed,lip⟩ := d.symb.stage i hi z hz
  exact ⟨lower,upper,sym,pairing_bound hL rep,speed,lip⟩

theorem spectral_nodes (c C L A t r : ℝ) (hc : 0 < c) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hr : 0 < r) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 ≤ R ∧
    ∀ {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : V → V) (M : V → Form V)
      (weak : V →ₗ[ℝ] Y) (y : ℕ → V) (N : ℕ) (k : ℝ),
      0 < k → k ≤ δ → (N:ℝ)*k ≤ t → HasBallFP V → Spectral F M weak y N k c C L A r →
      ∃ x : ℕ → V, x 0 = y 0 ∧
      (∀ i < N, x (i+1)-x i = k • F (avg (x i) (x (i+1)))) ∧
      (∀ i ≤ N, ‖x i-y i‖ ≤ R*k^2) ∧ R*k^2 ≤ r := by
  obtain ⟨δ,R,hδ,hR,get⟩ := time_nodes c C (L+2*L^2) (A+A^2+A) t r hc hC
    (by positivity) (by positivity) hr
  refine ⟨δ,R,hδ,hR,?_⟩
  intro V Y _ _ _ _ F M weak y N k hk sk time fp d
  exact get F M weak y N k hk sk time fp (d.toTube hk hL hA)

theorem choose_frequency {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ 0 < (m:ℝ) ∧ (m:ℝ)⁻¹ ≤ h^2 ∧ (m:ℝ)⁻¹ ≤ k^2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N:ℝ) (max (h^2)⁻¹ (k^2)⁻¹))
  have a : (N:ℝ) < m := (le_max_left _ _).trans_lt hm
  have b := (le_max_right _ _).trans_lt hm
  have p := lt_of_le_of_lt (by positivity : 0 ≤ (N:ℝ)) a
  refine ⟨m,by exact_mod_cast a,p,?_,?_⟩
  · have l := one_div_le_one_div_of_le (by positivity : 0 < (h^2)⁻¹)
      ((le_max_left _ _).trans b.le)
    simpa only [one_div, inv_inv] using l
  · have l := one_div_le_one_div_of_le (by positivity : 0 < (k^2)⁻¹)
      ((le_max_right _ _).trans b.le)
    simpa only [one_div, inv_inv] using l

#print axioms Spectral.toTube
#print axioms spectral_nodes
#print axioms choose_frequency
end EMKG.TimeRef
