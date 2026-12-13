import WaveMetricTrace
import WaveBase

/-! Metric components of the signed normal response. -/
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


def waveW (κ e μ : ℝ) (f : Fields) (s : Scalar) (z : SpaceTime) : V :=
  metricPart ((pureFlow κ e μ f (plusLapse s) z).1.1 - (pureFlow κ e μ f (minusLapse s) z).1.1)

def waveR (κ e μ : ℝ) (f : Fields) (s : Scalar) (z : SpaceTime) : V :=
  metricPart ((pureFlow κ e μ f (plusLapse s) z).1.2 - (pureFlow κ e μ f (minusLapse s) z).1.2)

theorem waveW_eq (κ e μ : ℝ) (hf : RegularFields f) (S : Test s) (z : SpaceTime) :
    waveW κ e μ f s z = s z • normalVelocity κ f z := by
  have E (a : Scalar) (A : Test a) (p : ∀ z, 0 < a z) :
      metricPart (pureFlow κ e μ f a z).1.1 = a z • normalVelocity κ f z := by
    change packInitial (q (pureFlow κ e μ f a z).1.1,0,0) = _
    rw [pure_metric_velocity κ e μ hf A p,← q_normalVelocity]
    change metricPart (a z • normalVelocity κ f z) = _
    rw [map_smul]
    have h : ((2:ℝ) • admK κ f z).transpose = (2:ℝ) • admK κ f z := by
      rw [Matrix.transpose_smul,Planar.admK_symmetric]
    rw [normalVelocity,part_pack h]
  rw [waveW,map_sub,E _ (plusLapse_test S) (plusLapse_pos s),
    E _ (minusLapse_test S) (minusLapse_pos s),← sub_smul]
  congr 1
  unfold plusLapse minusLapse
  ring

theorem waveW_dx (κ e μ : ℝ) (hf : RegularFields f) (S : Test s) (i : Axis) (z : SpaceTime) :
    spatialD (waveW κ e μ f s) z i =
      dx s i z • normalVelocity κ f z + s z • dx (normalVelocity κ f) i z := by
  rw [funext (waveW_eq κ e μ hf S)]
  exact lie_dx_smul S.left (normalVelocity_smooth κ hf) i z

theorem waveR_eq (κ e μ : ℝ) (f : Fields) (s : Scalar) (z : SpaceTime) :
    waveR κ e μ f s z = -(metricPart (metricEuler κ e μ f s z)) := by
  change _ = -(metricPart (-(pureFlow κ e μ f (plusLapse s) z).1.2 -
    -(pureFlow κ e μ f (minusLapse s) z).1.2))
  rw [waveR,← map_neg,neg_sub,neg_sub_neg]

theorem waveR_contract (κ e μ : ℝ) (f : Fields) (s : Scalar) (z : SpaceTime) :
    tr (f.X z) (waveR κ e μ f s z) = - waveTrace κ e μ f s z := by
  have B (U : V) : q (-(metricPart U)) = -(q U) := by
    have H (v : V) : q (-v) = -q v := by
      ext i j
      simp [q,neg_div]
    rw [H]
    exact congrArg Neg.neg ((piPure_components (fun _ => U) z).1)
  have E (v w : V) : tr v w = (q v * q w).trace := by
    simp only [tr,mix,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [waveR_eq,E,B,Matrix.mul_neg,Matrix.trace_neg,Matrix.trace_mul_comm]
  rfl

theorem waveR_principal (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (z : SpaceTime) :
    (-κ * lapse f z ^ 2 / (2 * volume f z)) * tr (f.X z) (waveR κ e μ f s z) =
       (κ * lapse f z ^ 2 / (2 * volume f z) * waveTrace κ e μ f (fun _ => 1) z) * s z +
       lapse f z ^ 2 * waveCovLap f s z := by
  have h : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  rw [waveR_contract,normalEuler_trace hk e μ hf hp S]
  unfold volume
  field_simp

#print axioms waveW_eq
#print axioms waveW_dx
#print axioms waveR_principal
end EMKG.Full.Geometry.Charged.Jets.ADM
