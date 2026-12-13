import PhysicalTrajectory

/-!
# Differential bound for the positive energy of the ten gravitational errors

The single constant is fixed on the compact chart before choosing a grid.
The reference trajectory may have a residual. D is an upper bound on the
squared norm of the explicit difference forcing at the time in question.
-/

noncomputable section
namespace EMKG.Full
open Set Repair.Wave Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (q N coeff wave)

set_option maxHeartbeats 1900000 in
theorem physical_rate (κ : ℝ) (S : Set V) (R : ℝ) (hc : IsCompact S)
    (hv : Convex ℝ S) (hp : ∀ X ∈ S, (q X).PosDef) (hn : ∀ X ∈ S, 0 < N X)
    (symbols : ∀ X ∈ S, Match (coeff κ) (wave κ) X) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h e μ : ℝ) (u : ℝ → Phase G)
        (ref source : ℝ → Fin 10 → State G) (cRef : ℝ → Metric G) (βRef : ℝ → Shift G)
        (t D : ℝ), h ≠ 0 → e ≠ 0 → Commuting T →
        OnShell T h κ e μ u t → Tube T h u S R t →
        (∀ k, EvolutionAt (fun s => ref s k)
          (rhs T (2*h)⁻¹ (cRef t) (βRef t) (ref t k) (source t k)) t) →
        (∑ k, normSq (forcing T h κ e μ u ref source cRef βRef t k)) ≤ D →
        DifferentiableAt ℝ (fun s => totalEnergy (fun _ => 1) (metricField (wave κ) (config u s))
          (error T h κ u ref s)) t ∧
        deriv (fun s => totalEnergy (fun _ => 1) (metricField (wave κ) (config u s))
          (error T h κ u ref s)) t ≤
          164 * K * ((∑ k, normSq (error T h κ u ref t k)) + D) := by
  have hd (X : V) (hx : X ∈ S) := (hp X hx).det_pos
  obtain ⟨C,hC⟩ := Physical.wave_chart_control κ S hc hv hd
  obtain ⟨B,hB,hR,hvel⟩ := Physical.uniform_velocity κ S hc hd hn R
  have hk : 1 ≤ C * B + 2 * (C * B) ^ 2 := by
    have hc' := hC.one
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hB), sq_nonneg (C*B)]
  refine ⟨_, hk, ?_⟩
  intro G _ T h e μ u ref source cRef βRef t D hh he ht hu b href hf
  have hD (x : G) := hd _ (b.chart x)
  have hN (x : G) := hn _ (b.chart x)
  obtain ⟨a, ha, heq⟩ := hu
  have hH := gravitational_law T h κ e μ hh he u a t ha heq fun x => ⟨hD x, hN x⟩
  have hcanon := canonical_of_variation T (2*h)⁻¹ (coeff κ) (wave κ)
    (matter T h e μ (u t).2) (config u) (moment u) t hH
    (fun x => Physical.coeff_regular κ _ (hD x) (hN x))
    (fun x => stress_regular T h e μ _ x _ (hD x))
    (fun x => Physical.wave_gauge_regular κ _ (hD x) (hN x))
    (fun x => symbols _ (b.chart x))
  have hb := Physical.wave_bounds T (2*h)⁻¹ κ (config u) (moment u) t S C B hC hB b.chart
    (fun x i => (b.centered x i).trans hR) (fun x i => (b.complement x i).trans hR)
    (fun x => hvel _ (b.chart x) _ (b.momentum x) _ (b.centered x))
  let c := fun s => metricField (wave κ) (config u s)
  let dc := metricRate T (2*h)⁻¹ (coeff κ) (wave κ) (config u) (moment u) t
  let β := shiftField (wave κ) (config u t)
  let E := error T h κ u ref
  let F := forcing T h κ e μ u ref source cRef βRef t
  have hc' (i j : I) (x : G) : HasDerivAt (fun s => c s i j x) (dc i j x) t :=
    (Physical.wave_metric_regular κ _ (hD x) (hN x) i j).hasFDerivAt.comp_hasDerivAt
      t (hcanon.qrate x)
  have hE (k : Fin 10) : EvolutionAt (fun s => E s k)
      (rhs T (2*h)⁻¹ (c t) β (E t k) (F k)) t :=
    canonical_difference T (2*h)⁻¹ (coeff κ) (wave κ) (matter T h e μ (u t).2)
      (config u) (moment u) t (EuclideanSpace.proj k) (fun s => ref s k)
      (cRef t) (βRef t) (source t k) ht hcanon (href k)
  have hder := total_hasDerivAt (fun _ => 1) c dc E _ t hb.symm hc' hE
  refine ⟨hder.differentiableAt, ?_⟩
  rw [hder.deriv]
  refine (total_rate_bound (fun _ => 1) T (2*h)⁻¹ (c t) dc β (E t) F
    (fun _ => zero_le_one) hb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (zero_le_one.trans hk))
  simp only [totalNormSq, one_mul]
  exact add_le_add le_rfl hf

#print axioms physical_rate
end EMKG.Full
