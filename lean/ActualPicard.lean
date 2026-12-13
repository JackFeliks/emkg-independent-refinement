import StepFixed

/-! A local contraction test on the unmodified midpoint equation.
No global extension, clipping, or reference trajectory enters the iteration. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter Metric
open Repair.Midpoint (mid)
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 1500000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outside its certified domain the totalized limit has no asserted meaning. -/
def picard (F : E → E) (k : ℝ) (x : E) :=
  limUnder atTop (fun n : ℕ => (Step.iterate F k x)^[n] x)

theorem mid_near (x y : E) : ‖mid y x - x‖ ≤ ‖y - x‖ := by
  have B := Step.mid_bound y x x x
  rw [Step.mid_self,sub_self,norm_zero,add_zero] at B
  linarith [norm_nonneg (y-x)]

theorem local_picard [CompleteSpace E] (F : E → E) (x : E) (k r M : ℝ)
    (K : ℝ≥0) (hr : 0 < r)
    (lip : LipschitzOnWith K F (closedBall x r))
    (bound : ∀ z ∈ closedBall x r, ‖F z‖ ≤ M)
    (small : |k| * M ≤ r / 2) (con : |k| * (K:ℝ) ≤ 1 / 2) :
    Step.Update F k x (picard F k x) ∧
    ‖picard F k x - x‖ ≤ r/2 ∧
    ‖picard F k x - x‖ ≤ |k| * M ∧
    (∀ y, ‖y-x‖ ≤ r → ‖y-picard F k x‖ ≤ 2*‖Step.residual F k x y‖) ∧
    Tendsto (fun n : ℕ => (Step.iterate F k x)^[n] x) atTop (𝓝 (picard F k x)) ∧
    (∀ n : ℕ, ‖(Step.iterate F k x)^[n] x - picard F k x‖ ≤
      (1/2:ℝ)^n * (|k| * M)) := by
  let f := Step.iterate F k x
  let s := closedBall x r
  have inn (y : E) : y ∈ s ↔ ‖y-x‖ ≤ r := by
    unfold s; rw [mem_closedBall,dist_eq_norm]
  have mem (y : E) (hy : y ∈ s) : mid y x ∈ closedBall x r :=
    (inn _).mpr ((mid_near x y).trans ((inn _).mp hy))
  have maps (y : E) (hy : y ∈ s) : ‖f y - x‖ ≤ |k| * M := by
    dsimp [f, Step.iterate]
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bound _ (mem _ hy)) (abs_nonneg _)
  have fmaps : MapsTo f s s :=
    fun y hy => (inn _).mpr ((maps y hy).trans (small.trans (half_le_self hr.le)))
  have l (y z : E) (hy : y ∈ s) (hz : z ∈ s) :
      ‖f y - f z‖ ≤ 1/2 * ‖y-z‖ := by
    dsimp [f,Step.iterate]
    rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul,Real.norm_eq_abs]
    have b := Step.mid_bound y x z x
    rw [sub_self,norm_zero,add_zero] at b
    have d : ‖mid y x - mid z x‖ ≤ ‖y-z‖ := b.trans (by linarith [norm_nonneg (y-z)])
    calc
      _ ≤ |k| * ((K:ℝ) * ‖y-z‖) :=
        mul_le_mul_of_nonneg_left ((lip.norm_sub_le (mem y hy) (mem z hz)).trans
          (mul_le_mul_of_nonneg_left d K.coe_nonneg)) (abs_nonneg _)
      _ ≤ 1/2 * ‖y-z‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right con (norm_nonneg _)
  have c : ContractingWith (1/2:ℝ≥0) (fmaps.restrict f s s) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro y z
    change dist (f y.val) (f z.val) ≤ _ * dist y.val z.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      (show dist (f y.val) (f z.val) ≤ (1/2:ℝ) * dist y.val z.val by
        simpa only [dist_eq_norm] using l _ _ y.property z.property)
  have hx : x ∈ s := mem_closedBall_self hr.le
  have cs : IsComplete s := isClosed_closedBall.isComplete
  obtain ⟨z,hz,hfix,conv,_⟩ := ContractingWith.exists_fixedPoint' cs fmaps c hx (edist_ne_top _ _)
  have eq : picard F k x = z := conv.limUnder_eq
  have B : ‖z-x‖ ≤ |k| * M := by simpa only [hfix.eq] using maps z hz
  rw [eq]
  refine ⟨Step.update_iff.mpr hfix,B.trans small,B,?_,conv,?_⟩
  · intro y hy
    have t := dist_triangle y (f y) z
    simp only [dist_eq_norm] at t
    have b := l y z ((inn _).mpr hy) hz
    rw [hfix.eq] at b
    have e : y - f y = Step.residual F k x y := by unfold f Step.iterate Step.residual; abel
    rw [e] at t
    linarith only [t,b]
  · intro n
    change ‖f^[n] x - z‖ ≤ _
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply,pow_zero,one_mul,norm_sub_rev]
      exact B
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      have h := l _ z (fmaps.iterate n hx) hz
      rw [hfix.eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

#print axioms local_picard
end EMKG.Full.Selector
