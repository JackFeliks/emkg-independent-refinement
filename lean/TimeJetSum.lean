import TimeJetMonomial
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise time differentiation under a geometric bound on the tail of each derivative. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

theorem smooth_series (u : ℕ → SpaceTime → CanonicalPoint)
    (hs : ∀ n, ContDiff ℝ ∞ (u n))
    (ht : ∀ n, ∀ k < n, ∀ z, ‖iteratedFDeriv ℝ k (u n) z‖ ≤ (1/2:ℝ)^n)
    (hb : ∀ n k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (u n) z‖ ≤ M) :
    ContDiff ℝ ∞ (fun z => ∑' n, u n z) ∧
    ∀ k z, D k (fun y => ∑' n, u n y) z = ∑' n, D k (u n) z := by
  choose M hM using hb
  let v (k n : ℕ) := if k < n then (1/2:ℝ)^n else M n k
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (v k) := by
    intro k _
    apply Summable.congr_atTop (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num))
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [v, hn]
  have bd : ∀ (k : ℕ) n z, (k : ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ k (u n) z‖ ≤ v k n := by
    intro k n z _
    unfold v
    split
    · exact ht n k ‹_› z
    · exact hM n k z
  have h : ContDiff ℝ ∞ (fun z => ∑' n, u n z) := contDiff_tsum (N := ⊤) hs hv bd
  refine ⟨h,?_⟩
  intro k z
  have A : Summable (fun n => iteratedFDeriv ℝ k (u n) z) :=
    .of_norm_bounded (hv k le_top) fun n => bd k n z le_top
  rw [D_as_iterated k h,iteratedFDeriv_tsum_apply (N := ⊤) hs hv bd le_top,
      ContinuousMultilinearMap.tsum_eval A]
  exact tsum_congr fun n => (D_as_iterated k (hs n) z).symm

#print axioms smooth_series
end EMKG.Full.Geometry.Charged.Jets
