import AutoChartFourier

/-! A compact convex region for the full lattice jet, with its configuration
restricted to the metric safety ball. Only the continuum configuration
needs a smallness bound. Compactness of the slab bounds all other slots. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep EMKG.Uniform.Torus
open Physical (V q N)
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

private def chartConfig : Jet →ₗ[ℝ] V where
  toFun j := j.2.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_of_config {t : ℝ} {f : Fields} (hf : RegularFields f)
    (center : V) (r : ℝ)
    (safe : ∀ X, ‖X-center‖ ≤ r → (q X).PosDef ∧ 0 < N X ∧ Timelike X)
    (strict : ∀ u ∈ Icc 0 t, ∀ x ∈ cube, ‖f.X (u,x) - center‖ < r) :
    ∃ U : Region, (∀ X ∈ U.chart, (q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
      InChart U f t := by
  obtain ⟨B,hB⟩ := (box_compact t 0).exists_bound_of_continuousOn
    (fullProfile_smooth f hf).continuous.continuousOn
  let L := max B 0 + 1
  let S := Metric.closedBall (0:Jet) L ∩ chartConfig ⁻¹' Metric.closedBall center r
  let W := Metric.ball (0:Jet) L ∩ chartConfig ⁻¹' Metric.ball center r
  have cfg : Continuous chartConfig := chartConfig.toContinuousLinearMap.continuous
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (Metric.isClosed_closedBall.preimage cfg)
  have hv : Convex ℝ S := (convex_closedBall _ _).inter
    ((convex_closedBall _ _).linear_preimage chartConfig)
  have hsafe (j : Jet) (hj : j ∈ S) :
      (q j.2.1.1).PosDef ∧ 0 < N j.2.1.1 ∧ Timelike j.2.1.1 := by
    apply safe
    have d : dist (chartConfig j) center ≤ r := Metric.mem_closedBall.mp hj.2
    rw [dist_eq_norm] at d
    exact d
  let U : Region := {
    S := S
    hc := hc
    hv := hv
    hs := fun j hj => ⟨(hsafe j hj).1.det_pos,(hsafe j hj).2.1⟩
    R := L
    hr := add_nonneg (le_max_right _ _) zero_le_one
    size := fun j hj => by simpa only [dist_zero_right] using Metric.mem_closedBall.mp hj.1 }
  have inside : W ⊆ interior S := by
    apply interior_maximal
    · exact fun _ h => ⟨Metric.ball_subset_closedBall h.1, Metric.ball_subset_closedBall h.2⟩
    · exact Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage cfg)
  refine ⟨U,?_,?_,?_⟩
  · rintro _ ⟨j,hj,rfl⟩
    exact (hsafe _ hj).1
  · rintro _ ⟨j,hj,rfl⟩
    exact (hsafe _ hj).2.2
  · intro u hu x hx
    apply inside
    constructor
    · rw [Metric.mem_ball,dist_zero_right,← fullProfile_zero f hf]
      exact lt_of_le_of_lt (hB (u,0,x) ⟨hu,⟨le_rfl,le_rfl⟩,hx⟩)
        (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
    · apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact strict u hu x hx

theorem auto_chart {s : ℕ} {t : ℝ} {f : Fields} (ord : 4 ≤ s)
    (hf : RegularFields f) (pf : PeriodicFields f) (a : Family.NearFlat s t f) :
    ∃ U : Region, (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
      InChart U f t := by
  apply chart_of_config hf a.center ((10*lattice)*a.R) a.safe
  intro u hu x _
  have hl : 0 < lattice := lt_of_lt_of_le zero_lt_one lattice_spec.1
  exact lt_of_le_of_lt (near_flat_config ord hf pf a u hu x)
    (mul_lt_mul_of_pos_left a.margin (by positivity))

#print axioms chart_of_config
#print axioms auto_chart
end EMKG.Full.Length
