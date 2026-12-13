import WaveRegular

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


def generator (κ e μ : ℝ) (f : Fields) : Option Axis → Scalar → Velocity
  | none, s => fun z => pureFlow κ e μ f (plusLapse s) z - pureFlow κ e μ f (minusLapse s) z
  | some i, s => lieVelocity e f i s

theorem generator_smooth (κ e μ : ℝ) (hf : RegularFields f) (a : Option Axis)
    (S : Test s) : ContDiff ℝ ∞ (generator κ e μ f a s) := by
  cases a with
  | none =>
    exact (flow_smooth κ e μ (normalFrame_regular hf (plusLapse_test S) (plusLapse_pos s))).sub
      (flow_smooth κ e μ (normalFrame_regular hf (minusLapse_test S) (minusLapse_pos s)))
  | some i => exact lieVelocity_smooth e hf i S

theorem generator_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) (S : Test s) : FieldPeriodic (generator κ e μ f a s) := by
  cases a with
  | none =>
    have D {v : Scalar} (B : Test v) (p : ∀ z, 0 < v z) :
        FieldPeriodic (pureFlow κ e μ f v) :=
      euler_periodic (continuumFlux_smooth κ e μ _ (normalFrame_regular hf B p))
        (continuumFlux_periodic κ e μ _ (normalFrame_regular hf B p) (normalFrame_periodic hp B))
    intro t x y h
    exact congrArg₂ (· - ·) (D (plusLapse_test S) (plusLapse_pos s) t x y h)
      (D (minusLapse_test S) (minusLapse_pos s) t x y h)
  | some i => exact lieVelocity_periodic e hf hp i S

#print axioms generator_periodic

end ADM

end EMKG.Full.Geometry.Charged.Jets
