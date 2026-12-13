import ZeroCompose
import ZeroSeries
import ZeroLeibniz
import ZeroScale
import ZeroAbsorb

/-! No loss of a derivative. In a quasilinear equation the highest derivative
of the state enters only through the single gradient in the product. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {M : V → (Axis → V) →L[ℝ] V} {s : V → V} {u : SpaceTime → V}
    {C S R : ℝ} {y : Spatial}

def qRate (s : V → V) (M : V → (Axis → V) →L[ℝ] V) (v : Domain → V) (w : Domain) :=
  s (v w) + M (v w) (gradD v w)

theorem rate_bound {v : Domain → V} {x : Domain} {n : ℕ}
    (hC : 0 < C) (hS : 0 < S) (hR : 0 < R)
    (hs : Expansion s (v x) C S) (hM : Expansion M (v x) C S)
    (hv : ContDiff ℝ ∞ v)
    (small : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i v x‖ ≤ (1/(16*S))*wt R i)
    (B : ℝ) (hb : 1/(16*S) ≤ B)
    (top : ‖iteratedFDeriv ℝ (n+1) v x‖ ≤ B*wt R (n+1)) :
    ‖iteratedFDeriv ℝ n (qRate s M v) x‖ ≤ C*wt R n + (16*C*B)*wt R (n+1) := by
  have P : 0 < B := lt_of_lt_of_le (by positivity) hb
  have e : ContDiffAt ℝ ∞ (s ∘ v) x := hs.analytic.contDiffAt.comp x hv.contDiffAt
  have m : ContDiffAt ℝ ∞ (M ∘ v) x := hM.analytic.contDiffAt.comp x hv.contDiffAt
  have g : ContDiffAt ℝ ∞ (gradD v) x := (smooth_gradD hv).contDiffAt
  have p := m.clm_apply g
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  change ‖iteratedFDeriv ℝ n ((s ∘ v) + fun z => (M ∘ v) z (gradD v z)) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (e.of_le hn) (p.of_le hn)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨_,a,b⟩ := hs
    exact compose_bound hC hS hR a b hv small
  · apply leibniz_wt hC P hR m g
    · obtain ⟨_,a,b⟩ := hM
      intro i hi
      exact compose_bound hC hS hR a b hv (fun k hk ki => small k hk (ki.trans hi))
    · intro i hi
      apply (gradD_bound hv x i).trans
      rcases hi.eq_or_lt with rfl | lt
      · exact top
      · exact (small (i+1) (by omega) lt).trans
          (mul_le_mul_of_nonneg_right hb (wt_pos hR _).le)

theorem scaled_estimate {v : Domain → V} (hv : ContDiff ℝ ∞ v)
    (hC : 0 < C) (hS : 0 < S) (hR : 0 < R)
    (hs : Expansion s (v (Xinc y)) C S) (hM : Expansion M (v (Xinc y)) C S)
    (trace : ∀ n : ℕ, 1 ≤ n → ‖iteratedFDeriv ℝ n (v ∘ Xinc) y‖ ≤ (1/(16*S))*wt R n)
    (law : ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ v z Taxis) (Xinc y)‖ =
      timeScale C (1/(16*S)) R * ‖iteratedFDeriv ℝ n (qRate s M v) (Xinc y)‖)
    (n : ℕ) (hn : 1 ≤ n) : ‖iteratedFDeriv ℝ n v (Xinc y)‖ ≤ (1/(16*S))*wt R n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ k =>
      have split := split_bound hv k y
      rw [law k] at split
      apply absorb_top hC (by positivity) hR k
        (split.trans (max_le_max (trace (k+1) hn) le_rfl))
      exact rate_bound hC hS hR hs hM hv (fun i ip il => ih i (by omega) ip)

#print axioms scaled_estimate
end EMKG.Full.Geometry.Charged.Jets
