import TimeJetAnalyticBound

/-! Uniform power series bounds after recentering. The double majorant
argument from TimeJetAnalyticBound is used before passage to derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

open scoped NNReal ENNReal
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private theorem series_factorial {g : V → W} {z : V}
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

private def shiftSum (p : FormalMultilinearSeries ℝ V W) (r s : ℝ≥0) (k : ℕ) :=
  ∑' l : Σ l : ℕ, { t : Finset (Fin (k + l)) // t.card = l },
    ‖p (k + l.1)‖₊ * r ^ l.1 * s ^ k

omit [CompleteSpace W] in
private theorem shiftSum_bound (p : FormalMultilinearSeries ℝ V W)
    {r s : ℝ≥0} (hs : (r + s : ℝ≥0∞) < p.radius)
    {y : V} (hy : ‖y‖₊ < r) (k : ℕ) :
    ‖p.changeOrigin y k‖₊ * s^k ≤ ∑' n, shiftSum p r s n := by
  have hr : (r : ℝ≥0∞) < p.radius := (le_add_right le_rfl).trans_lt hs
  have h : (‖y‖₊ : ℝ≥0∞) < p.radius := (ENNReal.coe_lt_coe.mpr hy).trans hr
  have H : Summable (shiftSum p r s) :=
    (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ hs)).2
  refine le_trans ?_ (H.le_tsum k (fun _ _ => bot_le))
  unfold shiftSum
  rw [NNReal.tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (p.nnnorm_changeOrigin_le k h).trans ?_
  exact (p.changeOriginSeries_summable_aux₂ h k).tsum_le_tsum
    (fun l => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy.le l.1) (by positivity))
    (p.changeOriginSeries_summable_aux₂ hr k)


def Expansion (g : V → W) (x : V) (C S : ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ V W, HasFPowerSeriesAt g p x ∧
    ∀ n : ℕ, ‖p n‖ ≤ C*S^n

variable {g : V → W} {z : V} {C S : ℝ}

omit [CompleteSpace W] in
theorem Expansion.mono (h : Expansion g z C S) (hC : 0 < C) (hS : 0 < S)
    {B R : ℝ} (hb : C ≤ B) (hr : S ≤ R) : Expansion g z B R := by
  obtain ⟨p,hp,H⟩ := h
  exact ⟨p,hp,fun n => (H n).trans (by have := hC.trans_le hb; gcongr)⟩

omit [CompleteSpace W] in
theorem Expansion.analytic (h : Expansion g z C S) : AnalyticAt ℝ g z :=
  ⟨_,h.choose_spec.1⟩

theorem Expansion.derivatives (h : Expansion g z C S) (n : ℕ) :
    ‖iteratedFDeriv ℝ n g z‖ ≤ C*S^n*(n.factorial:ℝ) := by
  obtain ⟨p,⟨r,hp⟩,H⟩ := h
  exact (series_factorial hp n).trans (mul_le_mul_of_nonneg_right (H n) (by positivity))

theorem uniform_series (h : AnalyticAt ℝ g z) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧ ∀ᶠ w in 𝓝 z, Expansion g w C S := by
  obtain ⟨p,ρ,hp⟩ := h
  obtain ⟨r,hr,hrρ⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  rw [zero_add] at hrρ
  obtain ⟨s,hs,hrs⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hrρ
  let A := ∑' n, shiftSum p r s n
  have rs : 0 < (s:ℝ) := hs
  refine ⟨(A:ℝ)+1,(s:ℝ)⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds z (show (0:ℝ)<r from hr)] with w hw
  have hy : ‖w-z‖₊ < r := by
    change ‖w-z‖ < (r:ℝ)
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have HH := hp.changeOrigin ((ENNReal.coe_lt_coe.mpr hy).trans hrρ)
  rw [add_sub_cancel] at HH
  refine ⟨_,HH.hasFPowerSeriesAt,?_⟩
  intro n
  have B : ‖p.changeOrigin (w-z) n‖₊ * s^n ≤ A :=
    shiftSum_bound p (hrs.trans_le hp.r_le) hy n
  have B' : ‖p.changeOrigin (w-z) n‖ * (s:ℝ)^n ≤ (A:ℝ) := by exact_mod_cast B
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos rs n)]
  linarith

#print axioms uniform_series
end EMKG.Full.Geometry.Charged.Jets
