import SpeedLip
import ActualSmooth

/-! A CFL ratio for uniqueness and a posteriori residual control in the same
compact region. No spatial increment bound is used in the uniqueness theorem. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open PositiveStep
open Repair.Midpoint (mid)
variable {G : Type} [Fintype G]

theorem jump_zero_eq {T : Shifts G} {h : ℝ} {x y : Phase G}
    (hj : jump T h x y ≤ 0) : y = x := by
  unfold jump at hj
  have eq := norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
  apply sub_eq_zero.mp
  apply (defectSq_eq_zero_iff T h _).mp
  unfold defectSq mass
  apply Finset.sum_eq_zero
  intro i _
  have j : J T h i (y-x) = 0 := congrFun eq i
  rw [j,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem midpoint_jump (T : Shifts G) (h : ℝ) (x y z : Phase G) :
    jump T h (mid y x) (mid z x) = 1/2 * jump T h y z := by
  have eq : (fun i => J T h i (mid z x - mid y x)) =
      (1/2 : ℝ) • (fun i => J T h i (z-y)) := by
    funext i
    rw [mid,mid,← smul_sub,add_sub_add_right_eq_sub,map_smul,Pi.smul_apply]
  unfold jump
  rw [eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem cfl_contract (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ)
      (x y z a b : Phase I), 0 < h → h ≤ 1 → |k| ≤ c*h →
      Inside T h U (mid y x) → Inside T h U (mid z x) →
      Canonical (H T h κ e μ) omega (mid y x) a → Canonical (H T h κ e μ) omega (mid z x) b →
      |k| * jump T h a b ≤ 1/2 * jump T h y z := by
  obtain ⟨K,hK,lip⟩ := velocity_lip U κ e μ he
  refine ⟨K⁻¹, by positivity, ?_⟩
  intro I _ T h k x y z a b hh sh sk hy hz ha hb
  have v := lip T h _ _ a b hh sh hy hz ha hb
  rw [midpoint_jump] at v
  calc
    _ ≤ K⁻¹*h * jump T h a b := mul_le_mul_of_nonneg_right sk (norm_nonneg _)
    _ ≤ K⁻¹ * (K * (1/2 * jump T h y z)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left v (by positivity)
    _ = _ := inv_mul_cancel_left₀ hK.ne' _

theorem cfl_residual (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ)
      (x y z b : Phase I), 0 < h → h ≤ 1 → |k| ≤ c*h →
      Inside T h U (mid y x) → Inside T h U (mid z x) →
      Update T h κ e μ k x y → Canonical (H T h κ e μ) omega (mid z x) b →
      jump T h y z ≤ 2 * ‖fun i => J T h i (z-x-k • b)‖ := by
  obtain ⟨c,hc,cn⟩ := cfl_contract U κ e μ he
  refine ⟨c,hc,?_⟩
  rintro I _ T h k x y z b hh sh sk hy hz ⟨a,eq,ha⟩ hb
  have bd := cn T h k x y z a b hh sh sk hy hz ha hb
  have eqv : (fun i => J T h i (z-y)) =
      (fun i => J T h i (z-x-k • b)) + k • (fun i => J T h i (b-a)) := by
    funext i
    have e : z-y = z-x-k • b + k • (b-a) := by
      rw [smul_sub,← eq]
      abel
    rw [e,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  have d : jump T h y z ≤ ‖fun i => J T h i (z-x-k • b)‖ + |k| * jump T h a b := by
    unfold jump
    rw [eqv]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  linarith only [d,bd]

theorem cfl_unique (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ)
      (x y z : Phase I), 0 < h → h ≤ 1 → |k| ≤ c*h →
      Inside T h U (mid y x) → Inside T h U (mid z x) →
      Update T h κ e μ k x y → Update T h κ e μ k x z → z = y := by
  obtain ⟨c,hc,est⟩ := cfl_residual U κ e μ he
  refine ⟨c,hc,?_⟩
  rintro I _ T h k x y z hh sh sk hy hz upd ⟨b,eq,hb⟩
  have v := est T h k x y z b hh sh sk hy hz upd hb
  apply jump_zero_eq (T:=T) (h:=h)
  rw [eq,sub_self,show (fun i => J T h i 0) = 0 by funext i; exact map_zero _,
    norm_zero,mul_zero] at v
  exact v

/-- Comparing to the stationary candidate uses the gradient at the initial
state alone. No increment bound on the solution or midpoint enters. -/
theorem cfl_jump (U : Region) (κ e μ C : ℝ) (he : e ≠ 0) (hC : 0 ≤ C) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ)
      (x y : Phase I), 0 < h → h ≤ 1 → |k| ≤ c*h →
      Inside T h U x → Inside T h U (mid y x) →
      (∀ i j, ‖J T h (T i j) x - J T h j x‖ ≤ C*h) →
      Update T h κ e μ k x y → jump T h x y ≤ |k| * M := by
  obtain ⟨c,hc,est⟩ := cfl_residual U κ e μ he
  obtain ⟨B,hB,bd⟩ := uniform_speed U κ e μ C he hC
  refine ⟨c,2*B,hc,by positivity,?_⟩
  intro I _ T h k x y hh sh sk hx hm inc upd
  let a := rhs T h κ e μ x
  have sm : ContDiffAt ℝ 1 (H T h κ e μ) x :=
    PreQ.grid_smooth hh.ne' he κ μ (fun i => U.hs _ (hx i))
  have can : Canonical (H T h κ e μ) omega x a :=
    PreQ.canonical_grid (sm.differentiableAt one_ne_zero)
  have st := est T h k x y x a hh sh sk hm (by rw [Step.mid_self]; exact hx)
    upd (by rw [Step.mid_self]; exact can)
  have small : ‖fun i => J T h i (x-x-k • a)‖ ≤ |k| * B := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) hB)).mpr
    intro i
    change ‖J T h i (x-x-k • a)‖ ≤ _
    rw [sub_self,zero_sub,map_neg,norm_neg,map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bd T h x a hh hx inc can i) (abs_nonneg _)
  have rev : jump T h x y = jump T h y x := by
    unfold jump
    rw [show (fun i => J T h i (y-x)) = -(fun i => J T h i (x-y)) by
      funext i; rw [Pi.neg_apply,← map_neg,neg_sub], norm_neg]
  rw [rev]
  exact st.trans ((mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

#print axioms cfl_jump
#print axioms cfl_contract
#print axioms cfl_residual
#print axioms cfl_unique
end EMKG.Full.Selector
