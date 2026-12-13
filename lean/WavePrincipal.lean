import WavePair
import WaveTrace
import WaveColumns
import WaveGradient
import WaveLie
import WaveMetric
/-! Compute the entire second-order symbol of the driver variation.
All other terms act on the weight by at most one spatial derivative. -/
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

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


namespace DriverWave


def remOp (κ e μ : ℝ) (f : Fields) (a b : Option Axis) (s : Scalar) : Scalar :=
  fun z => mult κ e μ f a b s z - if b=a then lap f s z else 0

theorem coeff_split (κ : ℝ) (f : Fields) (b : Option Axis) (z : SpaceTime)
    (X P : V) (Y : Axis → V) :
    coeffD κ f b z (X,P,Y) = coeffD κ f b z (X,0,0) +
      coeffD κ f b z (0,P,0) + coeffD κ f b z (0,0,Y) := by
  rw [← map_add,← map_add]
  simp [Prod.mk_add_mk]

theorem normal_P_first (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (b : Option Axis) :
    FirstOp (fun s z => coeffD κ f b z (0,waveR κ e μ f s z,0) -
      if b=none then lap f s z else 0) := by
  have E (s : Scalar) (z : SpaceTime) :=
    coeff_DP κ hf b z (waveR κ e μ f s z) (probe_P κ e μ f none s z).1
      (probe_P κ e μ f none s z).2
  cases b with
  | none =>
    apply (waveR_trace hk e μ hf hp).congr
    intro s _ z
    simp only [E,if_true,factor,lapse,volume]
  | some i =>
    apply FirstOp.zero.congr
    intro s _ z
    simp only [E, Option.some_ne_none,if_false,sub_zero]

theorem rem_normal (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (b : Option Axis) : FirstOp (remOp κ e μ f none b) := by
  have X := coeff_X κ hf hp b (W:=waveW κ e μ f) (waveW_op κ e μ hf hp)
  have Y := coeff_Y κ hf hp b (W:=fun s => spatialD (waveW κ e μ f s))
    (waveW_dx_op κ e μ hf hp)
  have P := normal_P_first hk e μ hf hp b
  apply ((X.add P).add Y).congr
  intro s _ z
  have J : jetG (probe κ e μ f none s) z =
      (waveW κ e μ f s z,waveR κ e μ f s z,spatialD (waveW κ e μ f s) z) := rfl
  unfold remOp mult
  rw [J,coeff_split κ f b z (waveW κ e μ f s z) (waveR κ e μ f s z) (spatialD (waveW κ e μ f s) z)]
  ring

def SW (f : Fields) (m : Axis) (s : Scalar) (z : SpaceTime) :=
  packInitial (lieQMatrix f m s z,0,0)
def SR (f : Fields) (m : Axis) (s : Scalar) (z : SpaceTime) :=
  packInitial (liePiMatrix f m s z,0,0)

theorem shift_X (κ e μ : ℝ) (f : Fields) (m : Axis) (s : Scalar) :
    (probe κ e μ f (some m) s).X = SW f m s :=
  funext fun z => part_pack (lieQ_symmetric f m s z)

theorem shift_P (κ e μ : ℝ) (f : Fields) (m : Axis) (s : Scalar) :
    (probe κ e μ f (some m) s).P = SR f m s :=
  funext fun z => part_pack (liePi_symmetric f m s z)

theorem shift_Y_first (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (m : Axis) (b : Option Axis) :
    FirstOp (fun s z => coeffD κ f b z (0,0,spatialD (SW f m s) z) -
      if b=some m then lap f s z else 0) := by
  have E (s : Scalar) (S : Test s) (z : SpaceTime) :=
    coeff_DY κ hf b z (spatialD (SW f m s) z)
      (fun i => by rw [← shift_X κ e μ f m s]; exact (probe_Y κ e μ hf _ S z i).1)
      (fun i => by rw [← shift_X κ e μ f m s]; exact (probe_Y κ e μ hf _ S z i).2)
  cases b with
  | none =>
    apply FirstOp.zero.congr
    intro s S z
    simp only [E s S, reduceCtorEq,if_false,sub_zero]
  | some i =>
    apply (lie_gamma_first hf hp m i).congr
    intro s S z
    simp only [E s S, Option.some.injEq]
    rfl

theorem rem_tangent (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (m : Axis) (b : Option Axis) : FirstOp (remOp κ e μ f (some m) b) := by
  have X := coeff_X κ hf hp b (W:=SW f m) (lie_q_first hf hp m)
  have P := coeff_P κ hf hp b (W:=SR f m) (lie_pi_first hf hp m)
  have Y := shift_Y_first κ e μ hf hp m b
  apply ((X.add P).add Y).congr
  intro s _ z
  unfold remOp mult jetG
  rw [shift_X,shift_P,coeff_split κ f b z (SW f m s z) (SR f m s z) (spatialD (SW f m s) z)]
  ring

theorem rem_first (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a b : Option Axis) : FirstOp (remOp κ e μ f a b) := by
  cases a with
  | none => exact rem_normal hk e μ hf hp b
  | some m => exact rem_tangent κ e μ hf hp m b

#print axioms rem_first

end DriverWave

end ADM

end EMKG.Full.Geometry.Charged.Jets
