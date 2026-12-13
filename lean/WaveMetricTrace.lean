import GaugeMetricHessian
import GaugeMonitor

/-! The trace of the variation with respect to the spatial metric. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} {f : Fields} {s : Scalar}


theorem metricEuler_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) : FieldPeriodic (metricEuler κ e μ f s) := by
  intro t x y h
  have P := pure_flow_periodic κ e μ hf hp (plusLapse_test S) (plusLapse_pos s) t x y h
  have M := pure_flow_periodic κ e μ hf hp (minusLapse_test S) (minusLapse_pos s) t x y h
  change -(pureFlow κ e μ f (plusLapse s) (t,x)).1.2 - -(pureFlow κ e μ f (minusLapse s) (t,x)).1.2 =
         -(pureFlow κ e μ f (plusLapse s) (t,y)).1.2 - -(pureFlow κ e μ f (minusLapse s) (t,y)).1.2
  rw [P,M]

def waveTrace (κ e μ : ℝ) (f : Fields) (s : Scalar) : Scalar :=
  fun z => (q (metricEuler κ e μ f s z) * q (f.X z)).trace

theorem waveTrace_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) : Test (waveTrace κ e μ f s) := by
  have E := metric_entry_test (metricEuler_smooth κ e μ hf S) (metricEuler_periodic κ e μ hf hp S)
  unfold waveTrace
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Linked.sum fun i => Linked.sum fun j => (E i j).mul (metric_entry_test hf.X hp.X j i)

def waveCovLap (f : Fields) (s : Scalar) : Scalar :=
  fun z => ((q (f.X z))⁻¹ * hess f s z).trace

theorem waveCovLap_test (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) : Test (waveCovLap f s) := by
  have H (i j) : Test (spatialHess f s i j) :=
    ((S.spatial j).spatial i).sub (Linked.sum fun k =>
      (levi_metric_test hf hp k i j).mul (S.spatial k))
  unfold waveCovLap
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,hess,Matrix.of_apply]
  exact Linked.sum fun i => Linked.sum fun j => (inv_metric_test hf hp i j).mul (H j i)

theorem normalQ_contract (κ : ℝ) (hf : RegularFields f) (z : SpaceTime)
    (s : ℝ) (A B : Mat) :
    (normalQ κ f z s A B * q (f.X z)).trace = s * (A * q (f.X z)).trace +
      2 * vol (f.X z) / κ * ((q (f.X z))⁻¹ * B).trace := by
  let X := q (f.X z)
  have he : IsUnit X.det := isUnit_iff_ne_zero.mpr (hf.det z).ne'
  have yx : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X he
  change ((s • A + (vol (f.X z)/κ) • ((X⁻¹ * B).trace • X⁻¹ - X⁻¹ * B * X⁻¹)) * X).trace =
    s * (A * X).trace + 2 * vol (f.X z) / κ * (X⁻¹ * B).trace
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_assoc (X⁻¹ * B),yx,Matrix.mul_one]
  simp only [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
  ring

theorem normalEuler_trace (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f)
    (hp : PeriodicFields f) (S : Test s) (z : SpaceTime) :
    waveTrace κ e μ f s z = s z * waveTrace κ e μ f (fun _ => 1) z +
      2 * vol (f.X z) / κ * waveCovLap f s z := by
  have V : Test (volume f) := test (volume_smooth hf)
    (fun t x y r => congrArg vol (hp.X t x y r))
  have L := waveTrace_test κ e μ hf hp S
  have R := (S.mul (waveTrace_test κ e μ hf hp (Linked.const 1))).add
    ((((Linked.const 2).mul V).div_const κ).mul (waveCovLap_test hf hp S))
  refine localize L R z.1 ?_ z.2
  intro r T
  have hW : ContDiff ℝ ∞ (fun w => r w • f.X w) := T.left.smul hf.X
  have pW : FieldPeriodic (fun w => r w • f.X w) := by
    intro t x y h
    simp only [T.periodic trivial t x y h,hp.X t x y h]
  have A := (normalQ_trace hk e μ hf hp S hW pW z.1).unique
    (normalQ_hessian hk e μ hf hp S hW pW z.1)
  have B (w : SpaceTime) : q (r w • f.X w) = r w • q (f.X w) := by
    ext i j
    simp [q,mul_div_assoc]
  simp only [B,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,normalQ_contract κ hf] at A
  exact A

#print axioms normalEuler_trace
end EMKG.Full.Geometry.Charged.Jets.ADM
