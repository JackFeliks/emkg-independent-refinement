import BridgeBase
import GaugeBareSmeared
/-! Remove the primary-driver work along a pure spatial metric variation
at one time, retaining the entire shift contribution. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Filter ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}
variable {W U : SpaceTime → V} {t : ℝ}

theorem metric_perturb (f : Fields) (U : SpaceTime → V) (r : ℝ) :
    perturb f (metricTest U) r = metricVariation f U r := by
  simp [perturb,metricTest,metricVariation]

theorem split_metric_work (hk : κ ≠ 0) (e μ : ℝ)
    (hp : PeriodicFields f) (P : ∀ x : Spatial, primaryZero f (t,x))
    (pU : FieldPeriodic U) (E : ∀ x : Spatial, U =ᶠ[𝓝 (t,x)] piPure W)
    (r : ℝ) (hr : RegularFields (metricVariation f U r)) :
    continuumH κ e μ (perturb f (metricTest U) r) t =
      spatialIntegral (fun z => lapse f z * H κ e μ (metricVariation f (piPure W) r) z) t +
      ∑ i, spatialIntegral (fun z => beta f i z * M κ e (perturb f (metricTest U) r) i z) t := by
  have B := metricVariation_periodic hp pU r
  let g := metricVariation f U r
  have L (x) : lapse g (t,x) = lapse f (t,x) := by
    simp only [lapse,g,metricVariation,Pi.add_apply,Pi.smul_apply,(E x).self_of_nhds]
    have H := (piPure_components W (t,x)).2.1
    simp [N] at H
    simp [N,H]
  have F (i) (x) : beta g i (t,x) = beta f i (t,x) := by
    have H := congrFun (piPure_components W (t,x)).2.2 i
    change shift (f.X (t,x) + r • U (t,x)) i = _
    rw [(E x).self_of_nhds]
    simp [shift] at H
    simp [beta,shift,H]
  rw [metric_perturb,bare_slice hk e μ hr B t (fun x _ => P x)]
  have C := ((lapse_test hr B).mul (H_test κ e μ hr B)).left.continuous
  have D (i) := ((beta_test hr B i).mul (M_test κ e hr B i)).left.continuous
  unfold admDensity
  rw [spatialIntegral_add C (continuous_finsetSum _ fun i _ => D i),
    spatialIntegral_sum _ D]
  change spatialIntegral (fun z => lapse g z * H κ e μ g z) t +
      ∑ i, spatialIntegral (fun z => beta g i z * M κ e g i z) t = _
  apply congrArg₂ (· + ·)
  · apply equal_slice
    intro x
    rw [L]
    exact congrArg (lapse f (t,x) * ·) (H_metric_germ κ e μ f (E x) r)
  · apply Finset.sum_congr rfl
    intro i _
    apply equal_slice
    intro x
    rw [F]

def normalEuler (κ e μ : ℝ) (f : Fields) (z : SpaceTime) :=
  normalQ κ f z (lapse f z) (q (metricEuler κ e μ f (fun _ => 1) z)) (hess f (lapse f) z)

theorem momentum_work (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (ht : t ∈ Icc 0 T)
    (P : ∀ x : Spatial, primaryZero f (t,x))
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) :
    spatialIntegral (fun z => - (q (dt f.P z) * q (W z)).trace) t =
      spatialIntegral (fun z => (normalEuler κ e μ f z * q (W z)).trace) t +
      ∑ i, spatialIntegral (fun z => - (liePiMatrix f i (beta f i) z * q (W z)).trace) t := by
  obtain ⟨U,hU,pU,he,near⟩ :=
    metric_near hf hp (piPure_smooth hW) (piPure_periodic pW) t
  have H := metricTest_smooth hU
  have R := metricTest_periodic pU
  have A := law t ht (metricTest U) H R
  have B := normalQ_hessian hk e μ hf hp (lapse_test hf hp) hW pW t
  have D := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ =>
    lie_canonical hk e hf hp i (beta_test hf hp i) H R t
  have Y := (B.fun_add D).congr_of_eventuallyEq
    (f₁:=fun r => continuumH κ e μ (perturb f (metricTest U) r) t) (by
      filter_upwards [near] with r hr
      exact split_metric_work hk e μ hp P pU he r hr)
  have L (x) (v : CanonicalPoint) :
      pointOmega v (fieldValue (metricTest U) (t,x)) = - (q v.1.2 * q (W (t,x))).trace := by
    simp [pointOmega,fieldValue,metricTest,(he x).self_of_nhds,metric_pair_trace,dot]
  rw [← show spatialIntegral (fun z => pointOmega (timeField f z) (fieldValue (metricTest U) z)) t =
      spatialIntegral (fun z => - (q (dt f.P z) * q (W z)).trace) t from
    equal_slice (fun x => L x (timeField f (t,x))),A.unique Y]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  apply equal_slice
  intro x
  rw [L]
  simp only [lieVelocity,q_packInitial _ (liePi_symmetric f i (beta f i) (t,x))]

#print axioms momentum_work
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
