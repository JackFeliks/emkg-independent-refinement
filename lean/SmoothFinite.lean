import SmoothSequence

/-! A hierarchy of finite-order accuracy tests. The same lifespan and
the same derivative bounds at each fixed order must work throughout. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.SmoothLimit
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f b : Fields} {a : ℕ → Fields}

def tol (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

structure Trial (κ e μ T : ℝ) (b : Fields) (B : ℕ → ℕ → ℝ) (n : ℕ) (f : Fields) : Prop where
  regular : RegularFields f
  periodic : PeriodicFields f
  trace : ∀ x, ‖fieldValue f (0,x) - fieldValue b (0,x)‖ ≤ tol n
  equation : ∀ t ∈ Icc 0 T, ∀ x : Spatial, ‖timeField f (t,x) - flow κ e μ f (t,x)‖ ≤ tol n
  bounds : ∀ k : ℕ, k ≤ n → ∀ R : ℕ, R ≤ n → ∀ z ∈ closedBall (0 : SpaceTime) R,
    ‖iteratedFDeriv ℝ k (prolong f) z‖ ≤ B k R

def Trials (κ e μ : ℝ) (b : Fields) :=
  ∃ T > 0, ∃ B : ℕ → ℕ → ℝ, ∀ n : ℕ, ∃ f, Trial κ e μ T b B n f

theorem tol_limit {F : Type} [NormedAddCommGroup F] {v : ℕ → F} {w : F}
    (h : ∀ n, ‖v n-w‖ ≤ tol n) : Tendsto v atTop (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) h

theorem assemble_trials {B : ℕ → ℕ → ℝ} (A : ∀ n, Trial κ e μ T b B n (a n)) :
    Approximation κ e μ T b a := by
  refine ⟨fun n => (A n).regular,fun n => (A n).periodic,
    ⟨fun n => prolong_smooth (A n).regular,?_⟩,
    fun x => tol_limit (fun n => (A n).trace x),?_⟩
  · intro k z
    obtain ⟨R,H⟩ := exists_nat_gt (‖z‖+1)
    refine ⟨B k R,?_⟩
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop R] with n kn rn
    intro w hw
    apply (A n).bounds k kn R rn w
    rw [mem_closedBall,dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hw
    linarith only [norm_sub_norm_le w z,H,hw]
  · intro t h x
    apply tol_limit
    intro n
    rw [sub_zero]
    exact (A n).equation t h x

theorem trials_iff (κ e μ : ℝ) (b : Fields)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    Trials κ e μ b ↔ ∃ (f : Fields) (T : ℝ), Development κ e μ T b f := by
  constructor
  · rintro ⟨T,ht,B,H⟩
    choose a A using H
    exact (smooth_iff κ e μ b ha).mpr ⟨T,ht,a,assemble_trials A⟩
  · rintro ⟨f,T,L⟩
    have H (k R : ℕ) : ∃ K : ℝ, ∀ z ∈ closedBall (0:SpaceTime) R,
        ‖iteratedFDeriv ℝ k (prolong f) z‖ ≤ K := by
      have D : ContDiff ℝ k (prolong f) := contDiff_infty.mp (prolong_smooth L.regular) k
      exact (isCompact_closedBall _ _).exists_bound_of_continuousOn D.continuous_iteratedFDeriv'.continuousOn
    choose B hB using H
    refine ⟨T,L.pos,B,fun n => ⟨f,L.regular,L.periodic,?_,?_,fun k _ R _ => hB k R⟩⟩
    · intro x
      rw [L.eq x,sub_self,norm_zero]
      unfold tol
      positivity
    · intro t h x
      have J : timeField f (t,x) = flow κ e μ f (t,x) :=
        (variational_iff κ e μ f L.regular L.periodic T).mp L.law t h x
      rw [J,sub_self,norm_zero]
      unfold tol
      positivity

#print axioms trials_iff
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
