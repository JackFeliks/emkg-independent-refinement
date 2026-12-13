import ZeroWeight
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A local product estimate for a coefficient acting on a differentiated
unknown. Only the finite orders used in the Leibniz sum need a common
neighborhood of differentiability. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
variable {D U V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem leibniz_wt {a : D → U →L[ℝ] V} {v : D → U} {x : D} {C B R : ℝ} {n : ℕ}
    (hC : 0 < C) (hB : 0 < B) (hR : 0 < R)
    (ha : ContDiffAt ℝ ∞ a x) (hv : ContDiffAt ℝ ∞ v x)
    (A : ∀ i ≤ n, ‖iteratedFDeriv ℝ i a x‖ ≤ C*wt R i)
    (Vb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i v x‖ ≤ B*wt R (i+1)) :
    ‖iteratedFDeriv ℝ n (fun z => a z (v z)) x‖ ≤ (16*C*B)*wt R (n+1) := by
  have H (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨s,hs,sa⟩ := ha.contDiffOn (H n) (by simp)
  obtain ⟨t,ht,tv⟩ := hv.contDiffOn (H n) (by simp)
  obtain ⟨u,hu,ho,hx⟩ := mem_nhds_iff.mp (Filter.inter_mem hs ht)
  have hd : UniqueDiffOn ℝ u := ho.uniqueDiffOn
  have K := norm_iteratedFDerivWithin_clm_apply (sa.mono (fun _ hy => (hu hy).1))
    (tv.mono (fun _ hy => (hu hy).2)) hd hx (n:=n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hd ((ha.clm_apply hv).of_le (H n)) hx] at K
  refine K.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (C*B) *
        ((n.choose i : ℝ) * wt R i * wt R (n-i+1)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hd (ha.of_le (H i)) hx,
        iteratedFDerivWithin_eq_iteratedFDeriv hd (hv.of_le (H (n-i))) hx]
      calc
        _ ≤ (n.choose i : ℝ) * (C * wt R i) * (B * wt R (n-i+1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (A i hi') (by positivity))
            (Vb _ (Nat.sub_le n i)) (norm_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hC.le (wt_pos hR _).le))
        _ = _ := by ring
    _ ≤ (C*B) * (16 * wt R (n+1)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (wt_shift_convolution hR n) (mul_nonneg hC.le hB.le)
    _ = _ := by ring

#print axioms leibniz_wt
end EMKG.Full.Geometry.Charged.Jets
