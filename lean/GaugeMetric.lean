import GaugeMetricFrame

/-! First variation of the actual smeared normal Hamiltonian in every
smooth spatial metric direction. No sign requirement on the test. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {W : SpaceTime → V} {s : Scalar}

def normalMetricEL (κ e μ : ℝ) (f : Fields) (s : Scalar) (z : SpaceTime) : V :=
  -(flow κ e μ (normalFrame f s) z).1.2

theorem normalMetricEL_smooth (κ e μ : ℝ) (hf : RegularFields f) (S : Test s)
    (pos : ∀ z, 0 < s z) : ContDiff ℝ ∞ (normalMetricEL κ e μ f s) :=
  (flow_smooth κ e μ (normalFrame_regular hf S pos)).fst.snd.neg

theorem normalQ_positive (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (pos : ∀ z, 0 < s z) (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral
      (fun z => s z * H κ e μ (metricVariation f W r) z) t)
      (spatialIntegral (fun z => ⟪normalMetricEL κ e μ f s z,piPure W z⟫) t) 0 := by
  obtain ⟨U,hU,pU,he,near⟩ := metric_near hf hp hW pW t
  have D := continuum_euler_variation κ e μ (normalFrame f s)
    (normalFrame_regular hf S pos) (normalFrame_periodic hp S)
    (metricTest (piPure U)) (metricTest_smooth (piPure_smooth hU))
    (metricTest_periodic (piPure_periodic pU)) t
  have R := D.congr_of_eventuallyEq
    (f₁:=fun r => spatialIntegral (fun z => s z * H κ e μ (metricVariation f W r) z) t) (by
      filter_upwards [near] with r hr
      rw [← normalFrame_variation,normalFrame_integral hk e μ hr (metricVariation_periodic hp pU r)
        S pos t]
      simp only [spatialIntegral,fun x => H_metric_germ κ e μ f (he x) r])
  apply R.congr_deriv
  simp [spatialIntegral,normalMetricEL,metricTest,piPure,fieldValue,pointOmega,dot,
    flow,fun x => (he x).self_of_nhds]

def plusLapse (s : Scalar) : Scalar := fun z => s z ^ 2 + s z + 1
def minusLapse (s : Scalar) : Scalar := fun z => s z ^ 2 + 1

theorem plusLapse_pos (s : Scalar) (z : SpaceTime) : 0 < plusLapse s z := by
  unfold plusLapse
  nlinarith [sq_nonneg (2 * s z + 1)]

theorem minusLapse_pos (s : Scalar) (z : SpaceTime) : 0 < minusLapse s z := by
  unfold minusLapse
  positivity

theorem plusLapse_test (S : Test s) : Test (plusLapse s) :=
  (S.sq.add S).add (Linked.const 1)

theorem minusLapse_test (S : Test s) : Test (minusLapse s) :=
  S.sq.add (Linked.const 1)

def metricEuler (κ e μ : ℝ) (f : Fields) (s : Scalar) (z : SpaceTime) : V :=
  normalMetricEL κ e μ f (plusLapse s) z - normalMetricEL κ e μ f (minusLapse s) z

theorem normalQ_variation (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral (fun z => s z * H κ e μ (metricVariation f W r) z) t)
      (spatialIntegral (fun z => ⟪metricEuler κ e μ f s z,piPure W z⟫) t) 0 := by
  have a := plusLapse_test S
  have b := minusLapse_test S
  have A := normalQ_positive hk e μ hf hp a (plusLapse_pos s) hW pW t
  have B := normalQ_positive hk e μ hf hp b (minusLapse_pos s) hW pW t
  obtain ⟨U,hU,pU,he,near⟩ := metric_near hf hp hW pW t
  have D := (A.fun_sub B).congr_of_eventuallyEq
    (f₁:=fun r => spatialIntegral (fun z => s z * H κ e μ (metricVariation f W r) z) t) (by
      filter_upwards [near] with r hr
      have E (l : Scalar) : spatialIntegral (fun z => l z * H κ e μ (metricVariation f W r) z) t =
          spatialIntegral (fun z => l z * H κ e μ (metricVariation f U r) z) t := by
        simp only [spatialIntegral,fun x => H_metric_germ κ e μ f (he x) r]
      rw [E s,E (plusLapse s),E (minusLapse s)]
      have G := (H_smooth κ e μ hr).continuous
      have Y (l : Scalar) (p : Test l) : Continuous
          (fun z => l z * H κ e μ (metricVariation f U r) z) := p.left.continuous.mul G
      rw [← spatialIntegral_sub (Y _ a) (Y _ b)]
      apply congrArg (fun u => spatialIntegral u t)
      funext z
      simp only [plusLapse,minusLapse]
      ring)
  apply D.congr_deriv
  have C := (piPure_smooth hW).continuous
  have X := (normalMetricEL_smooth κ e μ hf a (plusLapse_pos s)).continuous
  have Y := (normalMetricEL_smooth κ e μ hf b (minusLapse_pos s)).continuous
  rw [← spatialIntegral_sub (X.inner C) (Y.inner C)]
  simp only [metricEuler,inner_sub_left]

theorem normalQ_pure (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral
      (fun z => s z * H κ e μ (metricVariation f (piPure W) r) z) t)
      (spatialIntegral (fun z => ⟪metricEuler κ e μ f s z,piPure W z⟫) t) 0 := by
  have E : piPure (piPure W) = piPure W := by
    funext z
    exact congrArg (fun M => packInitial (M,0,0)) (piPure_components W z).1
  simpa only [E] using normalQ_variation hk e μ hf hp S (piPure_smooth hW) (piPure_periodic pW) t

theorem metric_pair_trace (A : V) (W : SpaceTime → V) (z : SpaceTime) :
    ⟪A,piPure W z⟫ = (q A * q (W z)).trace := by
  rw [← pair_jet,Repair.Frame.pair_formula]
  obtain ⟨Q,N₀,B⟩ := piPure_components W z
  simp only [tensor_jet,shift_jet,lapse_jet,Q,N₀,B,mul_zero,dotProduct_zero,add_zero]

theorem normalQ_trace (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral
      (fun z => s z * H κ e μ (metricVariation f (piPure W) r) z) t)
      (spatialIntegral (fun z => (q (metricEuler κ e μ f s z) * q (W z)).trace) t) 0 := by
  simpa only [metric_pair_trace] using normalQ_pure hk e μ hf hp S hW pW t

#print axioms normalQ_trace
#print axioms normalQ_positive
#print axioms normalQ_variation
#print axioms normalQ_pure
end EMKG.Full.Geometry.Charged.Jets.ADM
