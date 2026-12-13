import WaveBase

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


theorem prim_test (hf : RegularFields f) (hp : PeriodicFields f) (a : Option Axis) :
    Test (prim f a) := by
  cases a with
  | none => exact test (πN_smooth hf) (fun t x y r => congrArg N (hp.P t x y r))
  | some i => exact test (πB_smooth hf i) (fun t x y r =>
      congrArg (fun p => shift p i) (hp.P t x y r))

theorem adv_test (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) :
    Test (adv f s) :=
  (testDt S).sub (Linked.sum fun i => (beta_test hf hp i).mul (S.spatial i))

theorem cone_test (hf : RegularFields f) (hp : PeriodicFields f) (i j : Axis) :
    Test (cone f i j) :=
  (lapse_test hf hp).sq.mul (inv_metric_test hf hp i j)

theorem lap_test (hf : RegularFields f) (hp : PeriodicFields f) (S : Test s) :
    Test (lap f s) :=
  Linked.sum fun i => Linked.sum fun j => (cone_test hf hp i j).mul ((S.spatial j).spatial i)

namespace FirstOp
variable {u v : Scalar → Scalar} {c : Scalar}

theorem mul_right (hu : FirstOp u) (hc : Test c) : FirstOp (fun s z => u s z * c z) :=
  (hu.mul hc).congr (fun _ _ _ => mul_comm _ _)

theorem neg (hu : FirstOp u) : FirstOp (fun s z => -u s z) :=
  (hu.mul (Linked.const (-1))).congr (fun _ _ _ => neg_one_mul _)

theorem sub (hu : FirstOp u) (hv : FirstOp v) : FirstOp (fun s z => u s z - v s z) :=
  (hu.add hv.neg).congr (fun _ _ _ => (sub_eq_add_neg _ _).symm)

theorem sum {ι : Type} [Fintype ι] {u : ι → Scalar → Scalar} (h : ∀ i, FirstOp (u i)) :
    FirstOp (fun s z => ∑ i, u i s z) := by
  classical
  suffices ∀ I : Finset ι, FirstOp (fun s z => ∑ i ∈ I, u i s z) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : FirstOp (fun _ _ => 0))
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem test (hu : FirstOp u) (S : Test s) : Test (u s) := by
  induction hu with
  | zero => exact Linked.const _
  | val => exact S
  | space i => exact S.spatial i
  | add _ _ h g => exact h.add g
  | mul C _ h => exact C.mul h
  | congr _ e h => rw [← funext (e s S)]; exact h
end FirstOp

#print axioms adv_test
#print axioms FirstOp.test

end ADM

end EMKG.Full.Geometry.Charged.Jets
