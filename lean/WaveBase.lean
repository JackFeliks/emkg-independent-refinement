import GaugeMonitor
/-! Primary momenta, material derivatives and the candidate smooth subsidiary system. -/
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


def prim (f : Fields) : Option Axis → Scalar
  | none => πN f
  | some i => πB f i

def adv (f : Fields) (u : Scalar) : Scalar :=
  fun z => dt u z - ∑ i, beta f i z * dx u i z

def cone (f : Fields) (i j : Axis) : Scalar :=
  fun z => (lapse f z)^2 * inv (f.X z) i j

def lap (f : Fields) (u : Scalar) : Scalar :=
  fun z => ∑ i, ∑ j, cone f i j z * dx (dx u j) i z

def wave (f : Fields) (u : Scalar) : Scalar :=
  fun z => adv f (adv f u) z - lap f u z

def sizeSq (f : Fields) : Scalar := fun z => ∑ a : Option Axis,
  ((prim f a z)^2 + (adv f (prim f a) z)^2 + ∑ i, (dx (prim f a) i z)^2)

def WaveBound (f : Fields) (T : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ cube, ∀ a,
    (wave f (prim f a) (t,x))^2 ≤ C * sizeSq f (t,x)

inductive Lower (f : Fields) : Scalar → Prop where
  | zero : Lower f 0
  | val (a : Option Axis) : Lower f (prim f a)
  | space (a : Option Axis) (i : Axis) : Lower f (dx (prim f a) i)
  | speed (a : Option Axis) : Lower f (adv f (prim f a))
  | add {u v : Scalar} : Lower f u → Lower f v → Lower f (fun z => u z + v z)
  | mul {c u : Scalar} : ContDiff ℝ ∞ c → Lower f u → Lower f (fun z => c z * u z)

def defect (κ e μ : ℝ) (f : Fields) : Option Axis → Scalar
  | none => defectH κ e μ f
  | some i => defectM κ e μ f i

def StrongSubsidiary (κ e μ : ℝ) (f : Fields) (T : ℝ) : Prop :=
  ∀ a, ∃ r, Lower f r ∧ ∀ t ∈ Icc 0 T, ∀ x : Spatial,
    defect κ e μ f a (t,x) = - lap f (prim f a) (t,x) + r (t,x)

def WaveSystem (f : Fields) (T : ℝ) : Prop :=
  ∀ a, ∃ r, Lower f r ∧ ∀ t ∈ Icc 0 T, ∀ x : Spatial,
    wave f (prim f a) (t,x) = r (t,x)

inductive FirstOp : (Scalar → Scalar) → Prop where
  | zero : FirstOp (fun _ _ => 0)
  | val : FirstOp (fun s => s)
  | space (i : Axis) : FirstOp (fun s => dx s i)
  | add {u v : Scalar → Scalar} : FirstOp u → FirstOp v →
      FirstOp (fun s z => u s z + v s z)
  | mul {c : Scalar} {u : Scalar → Scalar} : Test c → FirstOp u →
      FirstOp (fun s z => c z * u s z)
  | congr {u v : Scalar → Scalar} : FirstOp u →
      (∀ s, Test s → ∀ z, u s z = v s z) → FirstOp v

#print axioms WaveBound

end ADM

end EMKG.Full.Geometry.Charged.Jets
