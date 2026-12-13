import TimeJetBase
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! Local uniform factorial bounds from one convergent multilinear series.
The common majorant sums over all choices of slots occupied by the
translation. The permutation formula applies to the full operator norm. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped NNReal ENNReal ContDiff
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

section Majorant
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private theorem derivative_factorial {g : V → W} {z : V}
    {p : FormalMultilinearSeries ℝ V W} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall g p z r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n g z‖ ≤ ‖p n‖ * (n.factorial:ℝ) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      refine ((p n).le_opNorm _).trans_eq ?_
      rw [Equiv.prod_comp σ (fun i => ‖v i‖)]
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      ring

private def majorant (p : FormalMultilinearSeries ℝ V W) (r s : ℝ≥0) (k : ℕ) :=
  ∑' l : Σ l : ℕ, { t : Finset (Fin (k + l)) // t.card = l },
    ‖p (k + l.1)‖₊ * r ^ l.1 * s ^ k

omit [CompleteSpace W] in
private theorem translated_bound (p : FormalMultilinearSeries ℝ V W)
    {r s : ℝ≥0} (hs : (r + s : ℝ≥0∞) < p.radius)
    {y : V} (hy : ‖y‖₊ < r) (k : ℕ) :
    ‖p.changeOrigin y k‖₊ * s^k ≤ ∑' n, majorant p r s n := by
  have hr : (r : ℝ≥0∞) < p.radius := (le_add_right le_rfl).trans_lt hs
  have h : (‖y‖₊ : ℝ≥0∞) < p.radius := (ENNReal.coe_lt_coe.mpr hy).trans hr
  have H : Summable (majorant p r s) :=
    (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ hs)).2
  refine le_trans ?_ (H.le_tsum k (fun _ _ => bot_le))
  unfold majorant
  rw [NNReal.tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (p.nnnorm_changeOrigin_le k h).trans ?_
  exact (p.changeOriginSeries_summable_aux₂ h k).tsum_le_tsum
    (fun l => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy.le l.1) (by positivity))
    (p.changeOriginSeries_summable_aux₂ hr k)

private theorem analytic_bound_aux {g : V → W} {z : V} (h : AnalyticAt ℝ g z) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧ ∀ w : V, ‖w-z‖ < δ →
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n g w‖ ≤ C*R^n*(n.factorial:ℝ) := by
  obtain ⟨p,ρ,hp⟩ := h
  obtain ⟨r,hr,hrρ⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  rw [zero_add] at hrρ
  obtain ⟨s,hs,hrs⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hrρ
  let A := ∑' n, majorant p r s n
  have rs : 0 < (s:ℝ) := hs
  refine ⟨r,(A:ℝ)+1,(s:ℝ)⁻¹,hr,by positivity,by positivity,?_⟩
  intro w hw n
  have hy : ‖w-z‖₊ < r := hw
  have HH := hp.changeOrigin ((ENNReal.coe_lt_coe.mpr hy).trans hrρ)
  rw [add_sub_cancel] at HH
  refine (derivative_factorial HH n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have B : ‖p.changeOrigin (w-z) n‖₊ * s^n ≤ A :=
    translated_bound p (hrs.trans_le hp.r_le) hy n
  have B' : ‖p.changeOrigin (w-z) n‖ * (s:ℝ)^n ≤ (A:ℝ) := by exact_mod_cast B
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos rs n)]
  linarith

end Majorant

theorem analytic_bound {g : SpaceTime → CanonicalPoint} {z : SpaceTime}
    (h : AnalyticAt ℝ g z) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧ ∀ w : SpaceTime, ‖w-z‖ < δ →
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n g w‖ ≤ C*R^n*(n.factorial:ℝ) :=
  analytic_bound_aux h

#print axioms analytic_bound
end EMKG.Full.Geometry.Charged.Jets
