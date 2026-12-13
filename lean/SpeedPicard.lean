import SpeedStep
import ChooseLimit

/-! Local acceptance supplies a ball around the initial state, sufficient
for the midpoints of all Picard iterates. The iterates need not be roots. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open PositiveStep Filter
open Repair.Midpoint (mid)
open scoped Topology
variable {G : Type} [Fintype G]

theorem jump_triangle (T : Shifts G) (h : ℝ) (x y z : Phase G) :
    jump T h x z ≤ jump T h x y + jump T h y z := by
  have eq : (fun i => J T h i (z-x)) =
      (fun i => J T h i (y-x)) + (fun i => J T h i (z-y)) := by
    funext i
    rw [show z-x = y-x+(z-y) by abel,map_add,Pi.add_apply]
  unfold jump
  rw [eq]
  exact norm_add_le _ _

theorem jump_swap (T : Shifts G) (h : ℝ) (x y : Phase G) :
    jump T h x y = jump T h y x := by
  unfold jump
  rw [show (fun i => J T h i (y-x)) = -(fun i => J T h i (x-y)) by
    funext i; rw [Pi.neg_apply,← map_neg,neg_sub], norm_neg]

theorem jump_rate_tendsto (T : Shifts G) (h : ℝ) (y : Phase G) (u : ℕ → Phase G)
    (R : ℝ) (bd : ∀ n : ℕ, jump T h y (u n) ≤ (1/2:ℝ)^n * R) :
    Tendsto u atTop (𝓝 y) := by
  let L : Phase G →ₗ[ℝ] (G → Jet) := LinearMap.pi (fun i => (J T h i).toLinearMap)
  have ker : LinearMap.ker L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have eq : L x = 0 := LinearMap.mem_ker.mp hx
    have j (i : G) : J T h i x = 0 := congrFun eq i
    exact (defectSq_eq_zero_iff T h x).mp (by simp [defectSq,Relative.mass,j])
  apply (LinearMap.isClosedEmbedding_of_injective ker).isEmbedding.tendsto_nhds_iff.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim : Tendsto (fun n : ℕ => (1/2:ℝ)^n*R) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).mul_const R
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  refine Eventually.of_forall fun n => ?_
  change ‖L (u n) - L y‖ ≤ _
  rw [← map_sub]
  exact bd n

structure PicardRate (T : Shifts G) (h κ e μ k : ℝ) (x y : Phase G) : Prop where
  eq : pick T h κ e μ k x = y
  converges : Tendsto (fun n : ℕ => (Step.iterate (rhs T h κ e μ) k x)^[n] x)
    atTop (𝓝 y)
  rate : ∀ n : ℕ, jump T h y ((Step.iterate (rhs T h κ e μ) k x)^[n] x) ≤
    (1/2:ℝ)^n * jump T h x y

theorem cfl_picard (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ) (x y : Phase I),
      0 < h → h ≤ 1 → |k| ≤ c*h → Update T h κ e μ k x y →
      (∀ z, jump T h x z ≤ jump T h x y → Inside T h U z) →
      PicardRate T h κ e μ k x y := by
  obtain ⟨c,hc,cn⟩ := cfl_contract U κ e μ he
  refine ⟨c,hc,?_⟩
  rintro I _ T h k x y hh sh sk ⟨a,eq,ha⟩ safe
  have zero : jump T h y y = 0 := by
    unfold jump
    rw [sub_self,show (fun i => J T h i 0) = 0 by funext i; exact map_zero _,norm_zero]
  have pos : 0 ≤ jump T h x y := norm_nonneg _
  have midin (z : Phase I) (hz : jump T h y z ≤ jump T h x y) : Inside T h U (mid z x) := by
    apply safe
    have md := midpoint_jump T h x x z
    rw [Step.mid_self] at md
    linarith only [md,hz,jump_triangle T h x y z]
  let F := Step.iterate (rhs T h κ e μ) k x
  have contract (z : Phase I) (hz : jump T h y z ≤ jump T h x y) :
      jump T h y (F z) ≤ 1/2 * jump T h y z := by
    let b := rhs T h κ e μ (mid z x)
    have sm : ContDiffAt ℝ 1 (H T h κ e μ) (mid z x) :=
      PreQ.grid_smooth hh.ne' he κ μ (fun i => U.hs _ (midin z hz i))
    have hb : Canonical (H T h κ e μ) omega (mid z x) b :=
      PreQ.canonical_grid (sm.differentiableAt one_ne_zero)
    have v := cn T h k x y z a b hh sh sk (midin y (zero.trans_le pos)) (midin z hz) ha hb
    have eqv : (fun i => J T h i (F z-y)) = k • (fun i => J T h i (b-a)) := by
      funext i
      have q : F z-y = k • (b-a) := by
        change k • b + x - y = _
        rw [smul_sub,← eq]
        abel
      rw [q,map_smul,Pi.smul_apply]
    unfold jump
    rw [eqv,norm_smul,Real.norm_eq_abs]
    exact v
  have rate : ∀ n : ℕ, jump T h y (F^[n] x) ≤ (1/2:ℝ)^n * jump T h x y := by
    intro n
    induction n with
    | zero => rw [Function.iterate_zero_apply,pow_zero,one_mul,jump_swap T h y x]
    | succ n ih =>
      have small := mul_le_of_le_one_left pos (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) ≤ 1) (n:=n))
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (contract _ (ih.trans small)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have lim := jump_rate_tendsto T h y (fun n : ℕ => F^[n] x) _ rate
  exact ⟨lim.limUnder_eq,lim,rate⟩

#print axioms cfl_picard
end EMKG.Full.Selector
