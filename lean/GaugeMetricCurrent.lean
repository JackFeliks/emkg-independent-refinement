import GaugeMetricLinear

/-! Regularity and periodicity of the Palatini flux for every
smooth metric perturbation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
variable {X W : SpaceTime → V} {s v : Scalar} {f : Fields} {κ : ℝ}

def connectionCurrent (f : Fields) (D : SpatialConnection) (a : Axis) (z : SpaceTime) :=
  ∑ i, ∑ j, (unitWeight f i j z * D a i j z - unitWeight f i a z * D j i j z)

theorem connectionCurrent_eq (f : Fields) (D : SpatialConnection) (a : Axis) (z : SpaceTime) :
    connectionCurrent f D a z = volume f z * connTrace f.X D a z := by
  simp only [connectionCurrent,volume,connTrace,unitWeight,mul_sum,mul_sub,mul_assoc]

theorem metric_inv_symm (A : V) (i j : Axis) : inv A i j = inv A j i := by
  have E : ((q A)⁻¹).transpose = (q A)⁻¹ := by rw [Matrix.transpose_nonsing_inv,q_symmetric]
  exact congrArg (fun M => M j i) E

theorem levi_comm (hX : ContDiff ℝ ∞ X) (k i j : Axis) (z : SpaceTime) :
    spatialLeviCivita X k i j z = spatialLeviCivita X k j i z := by
  rw [spatialLeviCivita_eq_gamma _ hX,spatialLeviCivita_eq_gamma _ hX,Shear.gamma_symmetric]

theorem connLinear_comm (hX : ContDiff ℝ ∞ X) (W : SpaceTime → V) (k i j : Axis) (z : SpaceTime) :
    connLinear X W k i j z = connLinear X W k j i z := by
  unfold connLinear
  refine sum_congr rfl fun a _ => ?_
  have S : q (spatialD W z a) i j = q (spatialD W z a) j i :=
    congrFun (congrFun (q_symmetric _) j) i
  simp only [S,fun b => levi_comm hX b i j z,add_comm]

theorem inv_metric_test (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (fun z => inv (f.X z) i j) :=
  test (contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j)
    (fun t x y r => congrArg (fun v => inv v i j) (hp.X t x y r))

theorem weight_metric_test (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (unitWeight f i j) := by
  have V : Test (volume f) := test (volume_smooth hf)
    (fun t x y r => congrArg vol (hp.X t x y r))
  exact V.mul (inv_metric_test hf hp i j)

theorem metric_entry_test (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (i j : Axis) :
    Test (fun z => q (W z) i j) :=
  test (contDiff_iff_contDiffAt.mpr fun _ => cd_q hW.contDiffAt i j)
    (fun t x y r => congrArg (fun v => q v i j) (pW t x y r))

theorem levi_metric_test (hf : RegularFields f) (hp : PeriodicFields f) (k i j : Axis) :
    Test (spatialLeviCivita f.X k i j) := by
  have A := metric_entry_test hf.X hp.X
  exact (Linked.sum fun a => (inv_metric_test hf hp k a).mul
    ((((A j a).spatial i).add ((A i a).spatial j)).sub ((A i j).spatial a))).div_const 2

theorem connLinear_test (hf : RegularFields f) (hp : PeriodicFields f)
    (hW : ContDiff ℝ ∞ W) (pW : FieldPeriodic W) (k i j : Axis) :
    Test (connLinear f.X W k i j) := by
  have A := metric_entry_test hW pW
  have B (a b c) : Test (fun z => q (spatialD W z a) b c) :=
    metric_entry_test (smooth_dx hW a) (field_derivative_periodic hW pW _) b c
  exact Linked.sum fun a => (inv_metric_test hf hp k a).mul
    (((((B i j a).add (B j i a)).sub (B a i j)).div_const 2).sub
      (Linked.sum fun b => (A a b).mul (levi_metric_test hf hp b i j)))

theorem connectionCurrent_test (hf : RegularFields f) (hp : PeriodicFields f)
    {D : SpatialConnection} (h : ∀ k i j, Test (D k i j)) (a : Axis) :
    Test (connectionCurrent f D a) :=
  Linked.sum fun i => Linked.sum fun j =>
    ((weight_metric_test hf hp i j).mul (h a i j)).sub
      ((weight_metric_test hf hp i a).mul (h j i j))

#print axioms connectionCurrent_test
end EMKG.Full.Geometry.Charged.Jets.ADM
