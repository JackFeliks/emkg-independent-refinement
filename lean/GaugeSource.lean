import GaugeWork
/-! Positive lapses span arbitrary signed tests. One pair of positive
frames also represents each pure shift. -/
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


structure Smearing where
  a : Scalar
  v : Axis → Scalar
  A : Test a
  B : ∀ i, Test (v i)
  pos : ∀ z, 0 < a z

namespace Smearing

def high (S : Test s) : Smearing where
  a z := s z ^ 2 + 1 + s z
  v _ _ := 0
  A := ((S.sq).add (Linked.const 1)).add S
  B _ := Linked.const 0
  pos z := by nlinarith [sq_nonneg (s z+1/2)]

def low (S : Test s) : Smearing where
  a z := s z ^ 2 + 1
  v _ _ := 0
  A := (S.sq).add (Linked.const 1)
  B _ := Linked.const 0
  pos z := by nlinarith [sq_nonneg (s z)]

def along (i : Axis) (S : Test s) : Smearing where
  a _ := 1
  v j := if j=i then s else fun _ => 0
  A := Linked.const 1
  B j := by split <;> first | exact S | exact Linked.const 0
  pos _ := one_pos

def unit : Smearing where
  a _ := 1
  v _ _ := 0
  A := Linked.const 1
  B _ := Linked.const 0
  pos _ := one_pos

def apply (d : Smearing) (f : Fields) := frozenFrame f d.a d.v
def probe (d : Smearing) (κ e μ : ℝ) (f : Fields) := directionOf κ e μ (d.apply f)
def energy (d : Smearing) (κ e μ : ℝ) (f : Fields) : Scalar :=
  fun z => freezeTest d.a z * H κ e μ f z + ∑ i, freezeTest (d.v i) z * M κ e f i z

variable (d : Smearing)

theorem reg (hf : RegularFields f) : RegularFields (d.apply f) :=
  frozen_regular hf d.A d.B d.pos

theorem per (hp : PeriodicFields f) : PeriodicFields (d.apply f) :=
  frozen_periodic hp d.A d.B

theorem smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fieldValue (d.probe κ e μ f)) :=
  direction_smooth κ e μ (d.reg hf)

theorem periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    PeriodicFields (d.probe κ e μ f) :=
  direction_periodic κ e μ (d.reg hf) (d.per hp)

theorem continuous (κ e μ : ℝ) (hf : RegularFields f) : Continuous (d.energy κ e μ f) :=
  ((frozen_test d.A).left.continuous.mul (H_smooth κ e μ hf).continuous).add
    (continuous_finsetSum _ fun i _ =>
      (frozen_test (d.B i)).left.continuous.mul (M_smooth κ e hf i).continuous)

theorem eval (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    continuumH κ e μ (d.apply f) = spatialIntegral (d.energy κ e μ f) := by
  funext t
  rw [bare_integrated hk e μ (d.reg hf) (d.per hp) (frame_primary _ _ _)]
  simp only [apply,frozenFrame,frame_H,frame_M,frame_shift]
  rfl

theorem action (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (spatialIntegral (d.energy κ e μ f))
      (-spatialIntegral (work κ e μ f (d.probe κ e μ f)) t) t := by
  rw [← d.eval hk e μ hf hp]
  exact frame_time_work hf hp law d.A d.B d.pos t ht

theorem normal_sub (κ e μ : ℝ) (f : Fields) (S : Test s) (z : SpaceTime) :
    (high S).energy κ e μ f z - (low S).energy κ e μ f z =
      freezeTest s z * H κ e μ f z := by
  simp only [energy,high,low,freezeTest]
  ring

theorem shift_sub (κ e μ : ℝ) (f : Fields) (S : Test s) (i : Axis) (z : SpaceTime) :
    (along i S).energy κ e μ f z - unit.energy κ e μ f z =
      freezeTest s z * M κ e f i z := by
  simp [energy,along,unit,freezeTest,ite_apply,ite_mul]

end Smearing

#print axioms Smearing.action

end ADM

end EMKG.Full.Geometry.Charged.Jets
