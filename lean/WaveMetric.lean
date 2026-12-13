import WaveMetricBase
import WaveRegular

/-! Extracting the second-order term in the normal response of the driver. -/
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


theorem wave_entry_test {u : SpaceTime → V} (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u)
    (j : Fin 10) : Test (fun z => u z j) :=
  test ((EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff.comp hu)
    (fun t x y h => congrArg (fun w : V => w j) (pu t x y h))

theorem waveW_op (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (j : Fin 10) :
    FirstOp (fun s z => waveW κ e μ f s z j) := by
  have E := wave_entry_test (normalVelocity_smooth κ hf) (normalVelocity_periodic κ hp) j
  apply (FirstOp.val.mul_right E).congr
  intro s S z
  rw [waveW_eq κ e μ hf S]
  rfl

theorem waveW_dx_op (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i : Axis) (j : Fin 10) :
    FirstOp (fun s z => spatialD (waveW κ e μ f s) z i j) := by
  have H := normalVelocity_smooth κ hf
  have P := normalVelocity_periodic κ hp
  have A := wave_entry_test H P j
  have B := wave_entry_test (smooth_dx H i) (field_derivative_periodic H P (direction i)) j
  apply (((FirstOp.space i).mul_right A).add (FirstOp.val.mul_right B)).congr
  intro s S z
  rw [waveW_dx κ e μ hf S]
  rfl

def waveConnection (f : Fields) (s : Scalar) (z : SpaceTime) : ℝ :=
  ∑ i, ∑ j, cone f i j z * ∑ k, spatialLeviCivita f.X k i j z * dx s k z

theorem waveConnection_op (hf : RegularFields f) (hp : PeriodicFields f) :
    FirstOp (waveConnection f) := by
  unfold waveConnection
  apply FirstOp.sum
  intro i
  apply FirstOp.sum
  intro j
  apply FirstOp.mul (cone_test hf hp i j)
  apply FirstOp.sum
  intro k
  exact FirstOp.mul (levi_metric_test hf hp k i j) (.space k)

theorem waveCovLap_eq (f : Fields) (s : Scalar) (z : SpaceTime) :
    lapse f z ^ 2 * waveCovLap f s z = lap f s z - waveConnection f s z := by
  unfold waveCovLap lap waveConnection
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,hess,Matrix.of_apply]
  rw [Finset.sum_comm (f:=fun i j => (q (f.X z))⁻¹ i j * spatialHess f s j i z)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (q (f.X z))⁻¹ j i = inv (f.X z) i j from metric_inv_symm (f.X z) j i]
  simp only [cone,dx,spatialHess,Finset.mul_sum,mul_sub,mul_assoc]
  rfl

theorem waveR_trace (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    FirstOp (fun s z => (-κ * lapse f z ^ 2 / (2 * volume f z)) *
      tr (f.X z) (waveR κ e μ f s z) - lap f s z) := by
  have V : Test (volume f) := test (volume_smooth hf)
    (fun t x y r => congrArg vol (hp.X t x y r))
  have D (z : SpaceTime) : 2 * volume f z ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hf.det z)).ne'
  have A := ((Linked.const κ).mul (lapse_test hf hp).sq).div ((Linked.const 2).mul V) D D
  have B := A.mul (waveTrace_test κ e μ hf hp (Linked.const 1))
  apply ((FirstOp.mul B .val).sub (waveConnection_op hf hp)).congr
  intro s S z
  rw [waveR_principal hk e μ hf hp S,waveCovLap_eq]
  ring

#print axioms waveW_op
#print axioms waveW_dx_op
#print axioms waveR_trace
end EMKG.Full.Geometry.Charged.Jets.ADM
