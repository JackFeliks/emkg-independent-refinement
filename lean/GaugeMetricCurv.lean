import GaugeMetricLocal

/-! The commutator of two metric variations is a variation of the
spatial curvature functional alone, also away from the constraints. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {W : SpaceTime → V} {s v : Scalar}

private theorem curv_sub (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    ∀ᶠ r : ℝ in 𝓝 0,
      spatialIntegral (fun z => s z * metricCurv κ (f.X + r • W) z) t =
        spatialIntegral (fun z => s z * H κ e μ (metricVariation f W r) z) t -
        spatialIntegral (fun z => s z * localMetricEnergy κ e μ f W r z) t := by
  obtain ⟨U,hU,pU,he,near⟩ := metric_near hf hp hW pW t
  filter_upwards [near] with r hr
  have P (x : Spatial) : f.X + r • U =ᶠ[𝓝 (t,x)] f.X + r • W := by
    filter_upwards [he x] with z hz
    simp only [Pi.add_apply,Pi.smul_apply,hz]
  have C : Continuous (fun z => s z * metricCurv κ (f.X + r • U) z) := by
    have Rc : ContDiff ℝ ∞ (spatialScalar (metricVariation f U r).X) :=
      contDiff_iff_contDiffAt.mpr fun _ =>
        spatialScalar_reg (by simp) hr (field_smooth hr).contDiffAt
    exact S.left.continuous.mul (((volume_smooth hr).continuous.mul Rc.continuous).neg.div_const κ)
  have L : (fun z => s z * localMetricEnergy κ e μ f U r z) =
      fun z => s z * H κ e μ (metricVariation f U r) z - s z * metricCurv κ (f.X + r • U) z := by
    funext z
    rw [H_metric_curv hk e μ r hr]
    ring
  have Q (x : Spatial) : localMetricEnergy κ e μ f U r (t,x) =
      localMetricEnergy κ e μ f W r (t,x) := by
    simp only [localMetricEnergy,normalMatterEnergy,volume,metricVariation,(P x).self_of_nhds]
  have R (x : Spatial) : metricCurv κ (f.X + r • U) (t,x) =
      metricCurv κ (f.X + r • W) (t,x) := by
    simp only [metricCurv,scalar_germ (P x),(P x).self_of_nhds]
  have F : Continuous (fun z => s z * H κ e μ (metricVariation f U r) z) :=
    S.left.continuous.mul (H_smooth κ e μ hr).continuous
  have E := spatialIntegral_sub F C t
  rw [← L] at E
  simp only [spatialIntegral,Q,R,fun x => H_metric_germ κ e μ f (he x) r] at E
  unfold spatialIntegral
  linarith only [E]

theorem weighted_metric_curv_rate (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (V : Test v)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => weightedMetricCurv κ f.X W s v r t)
      (spatialIntegral (fun z => (q (metricEuler κ e μ f s z) * q (v z • W z)).trace) t -
        spatialIntegral (fun z => s z * v z * localMetricSlope κ e μ f W z) t) 0 := by
  have h : ContDiff ℝ ∞ (v • W) := V.left.smul hW
  have p : FieldPeriodic (v • W) := by
    intro b x y r
    exact congrArg₂ (· • ·) (V.periodic trivial b x y r) (pW b x y r)
  have D := normalQ_variation hk e μ hf hp S h p t
  simp only [metric_pair_trace] at D
  exact (D.fun_sub (localMetric_rate κ e μ hf hW S V t)).congr_of_eventuallyEq
    (curv_sub hk e μ hf hp S h p t)

theorem weighted_metric_commutator (hk : κ ≠ 0) (e μ : ℝ)
    (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) (V : Test v)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => weightedMetricCurv κ f.X W s v r t -
      weightedMetricCurv κ f.X W v s r t)
      (spatialIntegral (fun z => (q (metricEuler κ e μ f s z) * q (v z • W z)).trace) t -
       spatialIntegral (fun z => (q (metricEuler κ e μ f v z) * q (s z • W z)).trace) t) 0 := by
  apply ((weighted_metric_curv_rate hk e μ hf hp S V hW pW t).fun_sub
    (weighted_metric_curv_rate hk e μ hf hp V S hW pW t)).congr_deriv
  simp only [mul_comm (v _) (s _)]
  ring

#print axioms weighted_metric_curv_rate
#print axioms weighted_metric_commutator
end EMKG.Full.Geometry.Charged.Jets.ADM
