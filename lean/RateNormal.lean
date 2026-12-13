import RateFrozen
import RateTangential

/-! Initial scalar rate. The frozen-metric matter derivative and the
curvature derivative vanish separately. The metric variation of the
coupled energy cancels the kinetic variation in the momentum slot. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


theorem kin_momentum_rate (hf : RegularFields f) (x : Spatial) {X : V} (hx : q X = 1) :
    let P := q (f.P (0,x))
    let W := q (dt f.P (0,x))
    HasDerivAt (fun t => kinN 1 X (f.P (t,x)))
      ((W * ((2:ℝ) • (P - (P.trace/2) • (1:Mat)))).trace) 0 := by
  intro P W
  have K (t : ℝ) : kinN 1 X (f.P (t,x)) =
      (q (f.P (t,x)) * q (f.P (t,x))).trace - (q (f.P (t,x))).trace^2 / 2 := by
    let B := q (f.P (t,x))
    change 1 / vol X * (((q X * B)*(q X*B)).trace - (q X*B).trace^2/2) = _
    rw [hx,Matrix.one_mul,show vol X = 1 by simp [vol,hx],div_one,one_mul]
  have A (i j : Axis) : HasDerivAt (fun t => q (f.P (t,x)) i j) (W i j) 0 := by
    have H := scalar_rate (contDiff_iff_contDiffAt.mpr fun _ => cd_q hf.P.contDiffAt i j) x
    rw [Planar.metric_dt hf.P] at H
    exact H
  have C : HasDerivAt (fun t => (q (f.P (t,x))*q (f.P (t,x))).trace)
      ((W*P).trace+(P*W).trace) 0 := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (A i j).fun_mul (A j i)
  have D : HasDerivAt (fun t => (q (f.P (t,x))).trace) W.trace 0 :=
    HasDerivAt.fun_sum (fun i _ => A i i)
  simp_rw [K]
  apply (C.fun_sub ((D.pow 2).div_const 2)).congr_deriv
  simp only [Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_smul,Matrix.trace_sub,
    smul_eq_mul,Matrix.trace_mul_comm P W]
  dsimp only [P]
  ring

theorem metric_work (d : MagneticData) (z : SpaceTime) (W : V) :
    let b := d.fields 1 2 1
    HasDerivAt (fun r : ℝ => kinN 1 (b.X z+r • W) (b.P z) +
      flatMatter d z (b.X z+r • W))
      (-(q (flow 1 2 1 b z).1.2 * q W).trace) 0 := by
  intro b
  have D := kinN_delta (d.metric_value 1 2 1 z) (b.P z) W
  have E := matter_line_rate d z (d.metric_value 1 2 1 z) W
  have H := flat_kinetic d z
  rw [kinetic_factor,(magnetic_slice_flat d 1 2 1).lapse,one_mul] at H
  have Q : q (flow 1 2 1 b z).1.2 =
      Matrix.diagonal (fun i => stress d i z) - Force.correction d z :=
    eq_sub_of_add_eq (Force.mixed d z)
  have F : (Matrix.diagonal (fun i => stress d i z) * q W).trace =
      ∑ i, stress d i z * q W i i := by simp [Matrix.trace]
  apply (D.fun_add E).congr_deriv
  rw [Q,Matrix.sub_mul,Matrix.trace_sub,F]
  dsimp only [b,Force.correction]
  rw [H,flat_form d z]
  ring

variable (d : MagneticData) (ht : 0 ≤ T) (hf : RegularFields f) (hp : PeriodicFields f)
    (eq : SliceEq f (d.fields 1 2 1)) (law : VariationalLaw 1 2 1 T f)
include ht hf hp eq law

theorem energy_rate (x : Spatial) :
    HasDerivAt (fun t => kinN 1 (f.X (t,x)) (f.P (t,x)) +
      energyAt (f.X (t,x)) f (t,x)) 0 0 := by
  let W := dt f.X (0,x)
  let A := (q (dt f.P (0,x)) * q W).trace
  have XP : f.X (0,x) = (d.fields 1 2 1).X (0,x) := congrArg (fun u => u.1.1) (eq x)
  have PP : f.P (0,x) = (d.fields 1 2 1).P (0,x) := congrArg (fun u => u.1.2) (eq x)
  have J : HasDerivAt (fun t : ℝ => mixedEnergy f x (f.X (0,x)+t • W,0)) (-A) 0 := by
    simp only [mixedEnergy,at_trace hf (d.regular 1 2 1) eq x,XP,PP,A,
      momentum_velocity d ht hf hp eq law]
    exact metric_work d (0,x) W
  have U : HasDerivAt (fun t => mixedEnergy f x (f.X (0,x),t)) A 0 := by
    have D := kin_momentum_rate hf x (initial_flat d eq x)
    dsimp only at D
    apply (D.fun_add (frozen_rate d ht hf hp eq law x)).congr_deriv
    dsimp only [A,W]
    rw [PP,flat_form d (0,x),q_velocity d ht hf hp eq law x,add_zero]
  have B : HasDerivAt (fun t => f.X (t,x)) W 0 := (field_value_derivative hf x 0).fst.fst
  exact (combine_rates (mixedEnergy_diff hf x) B J U).congr_deriv (neg_add_cancel A)

theorem normal_rate (x : Spatial) : dt (H 1 2 1 f) (0,x) = 0 := by
  have S : ContDiff ℝ ∞ (spatialScalar f.X) :=
    contDiff_iff_contDiffAt.mpr fun _ => spatialScalar_reg (by simp) hf
      (field_smooth hf).contDiffAt
  have C := magnetic_curvature d ht hf hp eq law x
  have U := scalar_rate (H_smooth 1 2 1 hf) x
  have D := (scalar_rate (volume_smooth hf) x).fun_mul (scalar_rate S x)
  have J : HasDerivAt (fun t => H 1 2 1 f (t,x)) 0 0 := by
    simp_rw [at_density hf]
    apply ((energy_rate d ht hf hp eq law x).fun_sub D).congr_deriv
    simp only [C.1,C.2,mul_zero,add_zero,sub_zero]
  exact U.unique J

#print axioms normal_rate

end ADM

end EMKG.Full.Geometry.Charged.Jets
