import StepComparatorValue
import StepComparatorTest

/-! Evaluation of a signed lapse and a signed shift, using positive
frame pairs even for tests of changing sign. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}

namespace Comparator
variable {n : ℕ} {t : ℝ} {a : Smear} {r l : Scalar} {c : Axis → Scalar}

abbrev GridTest := ∀ n : ℕ, ℝ → Phase (Grid n) → Grid n → ℝ
abbrev GridVector := ∀ n : ℕ, ℝ → Phase (Grid n) → Axis → Grid n → ℝ

def high (x : ℝ) := x^2 + 1 + x
def low (x : ℝ) := x^2 + 1

def normalGrid (κ e μ : ℝ) (v : GridTest) : Observable :=
  fun n t y => physical κ e μ n (fun x => (high (v n t y x),0)) y -
    physical κ e μ n (fun x => (low (v n t y x),0)) y

def covGrid (κ e μ : ℝ) (v : GridVector) : Observable :=
  fun n t y => physical κ e μ n (fun x => (1,fun i => v n t y i x)) y -
    phys κ e μ unitFrame n t y

variable {g : Input → ℝ} {w : Axis → Input → ℝ}

theorem normal_rate (p : Along κ e μ τ f u) (S : Test s) (a : External g) (v : GridTest)
    (baseEq : ∀ z, g (0,z,f.X z) = s z)
    (valueEq : ∀ n t (y : Phase (Grid n)) x,
      g (spacing n,(t,location n x),y.1.1 x) = v n t y x) :
    Values τ u (normalGrid κ e μ v) (spatialIntegral (fun z => s z * ADM.H κ e μ f z)) := by
  let d := normalLift a high (by unfold high; fun_prop) (by
    intro x; unfold high; nlinarith [sq_nonneg (x+1/2)])
  let e' := normalLift a low (by unfold low; fun_prop) (by
    intro x; unfold low; positivity)
  have A := lifted d p (up S) (fun n t y x => (high (v n t y x),0))
    (Eventually.of_forall fun n t _ => funext fun x => Prod.ext
      (congrArg high (baseEq (t,location n x))) rfl)
    (Eventually.of_forall fun n t _ => funext fun x => Prod.ext
      (congrArg high (valueEq n t (u n t) x)) rfl)
  have B := lifted e' p (down S) (fun n t y x => (low (v n t y x),0))
    (Eventually.of_forall fun n t _ => funext fun x => Prod.ext
      (congrArg low (baseEq (t,location n x))) rfl)
    (Eventually.of_forall fun n t _ => funext fun x => Prod.ext
      (congrArg low (valueEq n t (u n t) x)) rfl)
  have E := A.sub B (smearing_continuous _ _ _ _ p.hf) (smearing_continuous _ _ _ _ p.hf)
  have D (z : SpaceTime) : smearing κ e μ (up S) f z - smearing κ e μ (down S) f z =
      s z * ADM.H κ e μ f z := by
    simp [smearing,up,down,useFrame,Smearing.high,Smearing.low]
    ring
  simp only [D] at E
  exact E

theorem cov_rate (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (a : ∀ i, External (w i))
    (v : GridVector)
    (baseEq : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n, ∀ i,
      w i (0,(t,location n x),f.X (t,location n x)) = b i (t,location n x))
    (valueEq : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n, ∀ i,
      w i (spacing n,(t,location n x),(u n t).1.1 x) = v n t (u n t) i x) :
    Values τ u (covGrid κ e μ v) (spatialIntegral (fun z => ∑ i, b i z * M κ e f i z)) := by
  have A := lifted (spatialLift a) p (spatial B) (fun n t y x => (1,fun i => v n t y i x))
    (baseEq.mono fun _ E t ht => funext fun x => Prod.ext rfl (funext (E t ht x)))
    (valueEq.mono fun _ E t ht => funext fun x => Prod.ext rfl (funext (E t ht x)))
  have E := A.sub (p.values.1 unitFrame)
    (smearing_continuous _ _ _ _ p.hf) (smearing_continuous _ _ _ _ p.hf)
  have D (z : SpaceTime) : smearing κ e μ (spatial B) f z - smearing κ e μ unitFrame f z =
      ∑ i, b i z * M κ e f i z := by
    simp [smearing,spatial,unitFrame,useFrame,Smearing.unit]
  simp only [D] at E
  exact E

#print axioms normal_rate
#print axioms cov_rate
end Comparator
end EMKG.Full.Algebra
