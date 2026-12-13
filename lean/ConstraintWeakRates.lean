import ConstraintWeak

/-! Transport sources for the lapse and the three shift tests. -/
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


def normalB (κ e : ℝ) (f : Fields) : Scalar :=
  fun z => ∑ i, dx (lapse f) i z * raised κ e f i z
def normalF (κ e μ : ℝ) (f : Fields) (i : Axis) : Scalar :=
  fun z => beta f i z * H κ e μ f z + lapse f z * raised κ e f i z
def tangentB (κ e μ : ℝ) (f : Fields) (i : Axis) : Scalar :=
  fun z => dx (lapse f) i z * H κ e μ f z + ∑ j, dx (beta f j) i z * M κ e f j z
def tangentF (κ e : ℝ) (f : Fields) (i j : Axis) : Scalar :=
  fun z => beta f j z * M κ e f i z

structure WeakRates (κ e μ : ℝ) (f : Fields) : Prop where
  normal : Weak κ e μ f (H κ e μ f) (normalB κ e f) (normalF κ e μ f)
  tangent : ∀ i, Weak κ e μ f (M κ e f i) (tangentB κ e μ f i) (tangentF κ e f i)

theorem H_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) : Test (H κ e μ f) := by
  apply test (H_smooth κ e μ hf)
  intro t x y r
  simp only [H,volume,hp.X t x y r,(gravity_periodic κ e μ hf hp).1 t x y r]

theorem M_test (κ e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (j : Axis) :
    Test (M κ e f j) := by
  apply test (M_smooth κ e hf j)
  intro t x y r
  simp only [M,volume,hp.X t x y r,(gravity_periodic κ e 0 hf hp).2 j t x y r]

theorem raised_test (κ e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) (i : Axis) :
    Test (raised κ e f i) := by
  have I (j : Axis) : Test (fun z => inv (f.X z) i j) :=
    test (contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j)
      (fun t x y r => congrArg (fun v => inv v i j) (hp.X t x y r))
  exact Linked.sum (fun j => (I j).mul (M_test κ e hf hp j))

theorem lapse_test (hf : RegularFields f) (hp : PeriodicFields f) : Test (lapse f) :=
  test (lapse_smooth hf) (fun t x y r => congrArg N (hp.X t x y r))

theorem beta_test (hf : RegularFields f) (hp : PeriodicFields f) (i : Axis) : Test (beta f i) :=
  test (beta_smooth hf i) (fun t x y r => congrArg (fun w => shift w i) (hp.X t x y r))

theorem WeakRates.secondary (h : WeakRates κ e μ f) (hf : RegularFields f)
    (hp : PeriodicFields f) : Secondary κ e μ f := by
  have B := H_test κ e μ hf hp
  have C := M_test κ e hf hp
  have N := lapse_test hf hp
  have U := beta_test hf hp
  have J := raised_test κ e hf hp
  constructor
  · have L (i) := (U i).mul B
    have R (i) := N.mul (J i)
    refine h.normal.strong hf B (Linked.sum (fun i => (N.spatial i).mul (J i)))
      (fun i => (L i).add (R i)) ?_
    intro z
    unfold normalF
    simp only [localRate,normalB,normalRate,fun i => sum_dx (L i).left (R i).left i z,
      Finset.sum_add_distrib]
    ring
  · intro i
    refine (h.tangent i).strong hf (C i)
      (((N.spatial i).mul B).add (Linked.sum (fun j => ((U j).spatial i).mul (C j))))
      (fun j => (U j).mul (C i)) ?_
    intro z
    unfold tangentF
    simp only [localRate,tangentB,tangentRate,Finset.sum_add_distrib]
    ring

#print axioms WeakRates.secondary

end ADM

end EMKG.Full.Geometry.Charged.Jets
