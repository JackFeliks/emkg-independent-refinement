import GaugeCovNormalBase

/-! The exact normal-normal bracket of the two physical responses once
the curvature commutator is integrated. The matter identity, including
the scalar and vector slots, uses the Euler vector fields directly. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {s v : Scalar}

theorem normal_normal (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (V : Test v) (ps : ∀ z, 0<s z) (pv : ∀ z, 0<v z) (t : ℝ)
    (R : spatialIntegral (ricciCommutator κ f.X (normalVelocity κ f) s v) t =
      spatialIntegral (fun z => ∑ i, normalCovector s v i z * ∑ j, inv (f.X z) i j *
        ((-2 * volume f z / κ) * GaugeExample.vacuumMomentum f.X (admK κ f) j z)) t) :
    symp (pureFlow κ e μ f s) (pureFlow κ e μ f v) t =
      spatialIntegral (normalCurrent κ e f s v) t := by
  let W : Scalar := fun z =>
    pointOmega (pureFlow κ e μ f s z) (physicalPart (pureFlow κ e μ f v z))
  let D : Scalar := fun z => matterOmega (pureFlow κ e μ f s z) (pureFlow κ e μ f v z)
  have A := flow_smooth κ e μ (normalFrame_regular hf S ps)
  have B := flow_smooth κ e μ (normalFrame_regular hf V pv)
  have Wc : Continuous W := pointOmega_continuous A.continuous (part_smooth B).continuous
  have P := pure_pair_continuous κ e μ hf S V ps pv
  have Q := pure_pair_continuous κ e μ hf V S pv ps
  have E : (fun z => W z - D z) = fun z =>
      positiveMetricPair κ e μ f s v z - positiveMetricPair κ e μ f v s z :=
    funext (pure_pair_omega κ e μ hf S V ps pv)
  have Dc : Continuous D := by
    have H : D = fun z => W z -
        (positiveMetricPair κ e μ f s v z - positiveMetricPair κ e μ f v s z) := by
      funext z
      have A : W z - D z = positiveMetricPair κ e μ f s v z -
          positiveMetricPair κ e μ f v s z := congrFun E z
      rw [← A,sub_sub_cancel]
    rw [H]
    exact Wc.sub (P.sub Q)
  have M (j : Axis) (z : SpaceTime) :
      M κ e f j z = ((-2 * volume f z / κ) * GaugeExample.vacuumMomentum f.X (admK κ f) j z) +
        vol (f.X z)*matterMomentum e f j z := by
    unfold M momC volume
    field_simp
    ring
  have H : (fun z => normalCurrent κ e f s v z - D z) = fun z =>
      ∑ i, normalCovector s v i z * ∑ j, inv (f.X z) i j *
        ((-2 * volume f z / κ) * GaugeExample.vacuumMomentum f.X (admK κ f) j z) := by
    funext z
    have J := normal_matter_flow hk e μ hf hp S V ps pv z
    dsimp only [D,pureFlow]
    rw [J]
    simp only [normalCurrent,raised,M,mul_add,Finset.sum_add_distrib,add_sub_cancel_right]
  have F := metric_pair_ricci hk e μ hf hp S V t
  rw [positive_metric_pair hk e μ hf hp S V ps,positive_metric_pair hk e μ hf hp V S pv,R,
    ← spatialIntegral_sub P Q,← E,spatialIntegral_sub Wc Dc,
    ← H,spatialIntegral_sub (current_test κ e hf hp S V).left.continuous Dc] at F
  change spatialIntegral W t = _
  have J := congrArg (· + spatialIntegral D t) F
  simpa only [sub_add_cancel] using J

#print axioms normal_normal
end EMKG.Full.Geometry.Charged.Jets.ADM
