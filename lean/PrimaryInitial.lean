import PrimaryWeak

/-! The projected initialization leaves every primary component unchanged.
At fixed total time all the force tests with uniformly bounded size and
temporal variation converge on independent space and time refinements. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Physical
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
variable {κ e μ T t ε k : ℝ} {f : Fields} {n N : ℕ} {y : Phase (Grid n)}

open Repair.Midpoint (mid)
variable {x : ℕ → Phase (Grid n)} {b : Fields}

theorem primary_initial (eq : SliceEq f b) (p : ∀ x, primaryZero f (0,x))
    (e : ℝ) (n : ℕ) : primaryMomentum (initialGrid e b n) = 0 := by
  change primaryMomentum (samplePhase b n 0) = 0
  rw [← eq.samples]
  exact primary_sample p

theorem PrimaryTrack.prefix (R : PrimaryTrack κ e μ k ε N x)
    (start : primaryMomentum (x 0) = 0) (q : ℕ) (hq : q ≤ N) :
    primaryNorm (primaryIntegral κ e μ k x 0 q) ≤ ε := by
  rw [(R.blocks 0 q (Nat.zero_le _) hq).1,start,sub_zero]
  exact R.nodes q hq

theorem primary_exact_iff (hk : k ≠ 0) (start : primaryMomentum (x 0) = 0)
    (step : ∀ r < N, Update (moves n) (spacing n) κ e μ k (x r) (x (r+1))) :
    (∀ r ≤ N, primaryMomentum (x r) = 0) ↔
      (∀ r < N, primaryForce κ e μ (mid (x (r+1)) (x r)) = 0) := by
  constructor
  · intro h r hr
    funext j i
    have H := primary_step (step r hr) j i
    rw [h (r+1) hr,h r hr.le] at H
    exact (mul_eq_zero.mp (by simpa using H)).resolve_left hk
  · intro h r hr
    have E := primary_integral (Nat.zero_le r) hr step
    rw [start,sub_zero] at E
    rw [← E]
    funext j i
    apply Finset.sum_eq_zero
    intro l hl
    rw [h l ((Finset.mem_Ico.mp hl).2.trans_le hr)]
    simp

theorem primary_weak_joint (κ e μ T C B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m in ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)),
    ∀ x : ℕ → Phase (Grid m.1),
      PrimaryTrack κ e μ (T/(m.2:ℝ)) (jointError T C m) m.2 x →
      (∀ r < m.2, Update (moves m.1) (spacing m.1) κ e μ (T/(m.2:ℝ)) (x r) (x (r+1))) →
      ∀ i : Option Axis, ∀ a : ℕ → Grid m.1 → ℝ, ∀ p q : ℕ, p ≤ q → q ≤ m.2 →
        primaryTestCost a p q ≤ B →
        |primaryWork κ e μ (T/(m.2:ℝ)) x i a p q| < δ := by
  have E : Tendsto (fun m => B * jointError T C m)
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (𝓝 0) := by
    simpa only [mul_zero] using (jointError_zero T C).const_mul B
  filter_upwards [E.eventually (gt_mem_nhds hd)] with m h x R step i a p q hp hq hB
  have he : 0 ≤ jointError T C m := (Real.sqrt_nonneg _).trans (R.nodes 0 (Nat.zero_le _))
  exact (R.weak step i a hp hq).trans_lt ((mul_le_mul_of_nonneg_right hB he).trans_lt h)

#print axioms primary_initial
#print axioms PrimaryTrack.prefix
#print axioms primary_exact_iff
#print axioms primary_weak_joint
end EMKG.Full.Geometry.Charged.Jets.Cauchy
