import GaugeSplit
import GaugeBareMatter
import GaugeMetricRicciIntegral
import ConstraintEulerMetric

/-! The projected symplectic product of two normal Euler vector fields.
The metric velocities are derived from the full density. No ambient
evolution law or vanishing constraints are assumed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {s v : Scalar}

theorem pure_metric_velocity (κ e μ : ℝ) (hf : RegularFields f)
    (S : Test s) (ps : ∀ z, 0 < s z) (z : SpaceTime) :
    q (pureFlow κ e μ f s z).1.1 = normalP κ f z (s z) := by
  let d := normalFrame f s
  have E : RegularFields d := normalFrame_regular hf S ps
  have L (p) : shift (d.X p) = 0 := shift_packInitial _ _ _
  have B (j k) : shift (spatialD d.X z j) k = 0 := by
    rw [Planar.shift_spatial E.X]
    simp [L,spatialD]
  have Q : Planar.lieMetric (d.X z) (spatialD d.X z) = 0 := by
    ext i j
    simp [Planar.lieMetric,B,L]
  have K : admK κ d = admK κ f := frame_admK κ f s (fun _ _ => 0)
  have N0 : N (d.P z) = 0 := rfl
  change q (flow κ e μ d z).1.1 = _
  rw [Planar.metric_flow κ e μ E]
  simp only [Planar.metricRHS,Q,N0,K,zero_mul,zero_div,zero_smul,add_zero,sub_zero]
  rfl

theorem positive_metric_inner (κ e μ : ℝ) (hf : RegularFields f)
    (s : Scalar) (V : Test v) (pv : ∀ z, 0 < v z) (z : SpaceTime) :
    positiveMetricPair κ e μ f s v z =
      -⟪(pureFlow κ e μ f s z).1.2,metricPart (pureFlow κ e μ f v z).1.1⟫ := by
  rw [positiveMetricPair,← pure_metric_velocity κ e μ hf V pv]
  have A := metric_pair_trace (normalMetricEL κ e μ f s z)
    (fun p => (pureFlow κ e μ f v p).1.1) z
  rw [← A]
  change ⟪-(pureFlow κ e μ f s z).1.2,metricPart (pureFlow κ e μ f v z).1.1⟫ = _
  rw [inner_neg_left]

theorem pure_pair_continuous (κ e μ : ℝ) (hf : RegularFields f)
    (S : Test s) (V : Test v) (ps : ∀ z, 0 < s z) (pv : ∀ z, 0 < v z) :
    Continuous (positiveMetricPair κ e μ f s v) := by
  have A : Continuous (pureFlow κ e μ f s) :=
    (flow_smooth κ e μ (normalFrame_regular hf S ps)).continuous
  have B : Continuous (pureFlow κ e μ f v) :=
    (flow_smooth κ e μ (normalFrame_regular hf V pv)).continuous
  rw [funext (positive_metric_inner κ e μ hf s V pv)]
  exact (A.fst.snd.inner (𝕜:=ℝ) (metricPart.continuous.comp B.fst.fst)).neg

theorem pure_pair_omega (κ e μ : ℝ) (hf : RegularFields f)
    (S : Test s) (V : Test v) (ps : ∀ z, 0 < s z) (pv : ∀ z, 0 < v z) (z : SpaceTime) :
    pointOmega (pureFlow κ e μ f s z) (physicalPart (pureFlow κ e μ f v z)) -
      matterOmega (pureFlow κ e μ f s z) (pureFlow κ e μ f v z) =
    positiveMetricPair κ e μ f s v z - positiveMetricPair κ e μ f v s z := by
  rw [positive_metric_inner κ e μ hf s V pv,positive_metric_inner κ e μ hf v S ps]
  let a := pureFlow κ e μ f s z
  let b := pureFlow κ e μ f v z
  change (⟪a.1.1,metricPart b.1.2⟫ - ⟪a.1.2,metricPart b.1.1⟫ + matterOmega a b) -
    matterOmega a b = -⟪a.1.2,metricPart b.1.1⟫ - -⟪b.1.2,metricPart a.1.1⟫
  rw [metric_adjoint a.1.1,real_inner_comm (metricPart a.1.1)]
  ring

#print axioms pure_metric_velocity
#print axioms pure_pair_omega
end EMKG.Full.Geometry.Charged.Jets.ADM
