import Sampling
import Spectral

/-! The two implicit problems are solved in sequence. Independent positive
thresholds are fixed before either grid or auxiliary space is chosen. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {G : Type} [Fintype G] [Nonempty G]

theorem close_window {B ρ : ℝ} (hB : 0 ≤ B) (hr : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, 0 < k → k ≤ δ → B*k^2 ≤ ρ := by
  refine ⟨min 1 (ρ/(B+1)),lt_min zero_lt_one (by positivity),?_⟩
  intro k hk sk
  have b := (le_div_iff₀ (show 0 < B+1 by positivity)).mp (sk.trans (min_le_right _ _))
  have a : k^2 ≤ k := by nlinarith only [hk,sk.trans (min_le_left _ _)]
  linarith only [mul_le_mul_of_nonneg_left a hB,b,hk]

/-- At each step the true auxiliary midpoint lies inside the ball where
the single-state spatial test was established. -/
theorem stage_in_ball {p q a b : E} {r : ℝ} (l : ‖p-a‖ ≤ r) (s : ‖q-b‖ ≤ r) :
    ‖avg p q - avg a b‖ ≤ r := by
  rw [show avg p q - avg a b = (1/2:ℝ) • ((p-a)+(q-b)) by unfold avg; module,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [l,s,norm_add_le (p-a) (q-b)]

omit [Nonempty G] in
theorem auxiliary_compare {T : Shifts G} {h κ e μ L P k r : ℝ}
    {N : ℕ} {S : E →ₗ[ℝ] Phase G} {F : E → E} {x y : ℕ → E}
    (steps : ∀ i < N, x (i+1)-x i = k • F (avg (x i) (x (i+1))))
    (close : ∀ i ≤ N, ‖x i-y i‖ ≤ r)
    (test : ∀ i < N, ∀ w, ‖w-avg (y i) (y (i+1))‖ ≤ r → SpatialTest T h κ e μ L P S F w) :
    ∀ i < N, Compare T h κ e μ L k (P^2*(Fintype.card G:ℝ)*(h^2)^2)
      (S (x i)) (S (x (i+1))) := by
  intro i hi
  exact sampled_step (steps i hi) (test i hi _ (stage_in_ball (close i hi.le) (close _ hi)))

theorem joined_branch (U : Region) (κ e μ L P t ρ V H Λ B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X) (hr : 0 < ρ) (hV : 0 < V)
    (hH : 0 ≤ H) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (law : SplitLaw U κ e μ L) :
    ∃ η δ R Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ R ∧ 0 ≤ Z ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : Shifts I) (h k m : ℝ) (N : ℕ)
      (x₀ : Phase I) (f : ℝ → Phase I)
      {D Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : D → D) (M : D → Form D)
      (weak : D →ₗ[ℝ] Y) (y : ℕ → D) (S : D →ₗ[ℝ] Phase I),
      0 < h → h ≤ η → 0 < k → k ≤ δ → Commuting T → BallFP T h →
      (N:ℝ)*k ≤ t → (Fintype.card I:ℝ)*h^3 ≤ V →
      HasBallFP D → Spectral F M weak y N k c C a A r →
      Sampling U T h k H ρ Λ m N S y f →
      observedRms T h (x₀-f 0) ≤ B*h^2 →
      (∀ i < N, ∀ w, ‖w-avg (y i) (y (i+1))‖ ≤ r → SpatialTest T h κ e μ L P S F w) →
      ∃ (u : ℕ → D) (x : ℕ → Phase I),
        u 0 = y 0 ∧ (∀ i < N, u (i+1)-u i = k • F (avg (u i) (u (i+1)))) ∧
        (∀ i ≤ N, ‖u i-y i‖ ≤ R*k^2) ∧
        x 0 = x₀ ∧ (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) ∧
        (∀ i ≤ N, Inside T h U (x i) ∧ observedRms T h (x i-S (u i)) ≤ Z*h^2) ∧
        ControlOnCells T h k e (Z*(h^2+k^2)) N x f := by
  obtain ⟨δ₀,R,hδ₀,hR,timeSolve⟩ := spectral_nodes c C a A t r hc hC ha hA hs
  let J₀ := H*R+H
  have hj : 0 ≤ J₀ := by unfold J₀; positivity
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hj hr
  obtain ⟨η,δ₂,Z,hη,hδ₂,hZ,spaceSolve⟩ :=
    independent_branch U κ e μ L ((B+H)^2) (P^2) t ρ V (J₀+Λ)
      hκ he hp ht (sq_nonneg _) (sq_nonneg _) hr hV (add_nonneg hj hΛ) law
  refine ⟨η,min δ₀ (min δ₁ δ₂),R,Z,hη,lt_min hδ₀ (lt_min hδ₁ hδ₂),hR,hZ,?_⟩
  intro I _ _ T h k m N x₀ f D Y _ _ _ _ F M weak y S hh sh hk sk comm fp
    time volume tfp spec sam init test
  obtain ⟨u,u0,steps,close,cap⟩ := timeSolve F M weak y N k hk
    (sk.trans (min_le_left _ _)) time tfp spec
  have limits := sk.trans (min_le_right _ _)
  have size := small k hk (limits.trans (min_le_left _ _))
  have point := sample_error sam hH close
  have buf (i : ℕ) (hi : i ≤ N) : BufferAt U T h (S (u i)) ρ :=
    move_buffer (sam.clearance i hi) (fun j => (point i hi j).trans size)
  have nodes (i : ℕ) (hi : i ≤ N) : observedRms T h (S (u i) - f (i*k)) ≤ J₀*k^2 :=
    point_to_rms (by positivity) (point i hi)
  have cells := cell_error (u:=fun i => S (u i)) hk.le hΛ sam.regular nodes
  have start : defectSq T h (x₀-S (u 0)) ≤ (B+H)^2*(Fintype.card I:ℝ)*(h^2)^2 := by
    rw [u0]
    refine start_budget hB hH init ?_
    intro i
    have d := sam.projected 0 (Nat.zero_le _) i
    rw [Nat.cast_zero,zero_mul] at d
    exact d.trans (mul_le_mul_of_nonneg_left sam.space hH)
  have cmp := auxiliary_compare steps (fun i hi => (close i hi).trans cap) test
  obtain ⟨x,run⟩ := spaceSolve T h k N x₀ (fun i => S (u i)) f hh sh hk.le
    (limits.trans (min_le_right _ _)) comm fp time volume buf start cmp
    (fun i hi => (nodes i hi).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hΛ) (sq_nonneg k))) cells
  exact ⟨u,x,u0,steps,close,run⟩

#print axioms close_window
#print axioms stage_in_ball
#print axioms auxiliary_compare
#print axioms joined_branch
end EMKG.Full.PositiveStep
