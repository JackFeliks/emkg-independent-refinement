import GravitySampling
import EdgeVelocity
import Reconstruction

/-! Common physical inputs, single-orientation observation and the local
cotangent pairing in canonical coordinates. -/
noncomputable section
namespace EMKG.Full
open Physical
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff

abbrev Axis := Fin 3
abbrev OJet := GJet × (Plane × Plane) × MatterLift.Signed
abbrev SignedPoint := ℝ × SpaceTime

structure Fields where
  X : SpaceTime → V
  P : SpaceTime → V
  A : Axis → SpaceTime → ℝ
  φ : SpaceTime → Plane
  E : Axis → SpaceTime → ℝ
  p : SpaceTime → Plane

structure RegularFields (f : Fields) : Prop where
  X : ContDiff ℝ ∞ f.X
  P : ContDiff ℝ ∞ f.P
  A : ∀ i, ContDiff ℝ ∞ (f.A i)
  φ : ContDiff ℝ ∞ f.φ
  E : ∀ i, ContDiff ℝ ∞ (f.E i)
  p : ContDiff ℝ ∞ f.p
  det : ∀ z, 0 < (q (f.X z)).det
  lapse : ∀ z, 0 < N (f.X z)

structure PeriodicFields (f : Fields) : Prop where
  X : FieldPeriodic f.X
  P : FieldPeriodic f.P
  A : ∀ i, FieldPeriodic (f.A i)
  φ : FieldPeriodic f.φ
  E : ∀ i, FieldPeriodic (f.E i)
  p : FieldPeriodic f.p

def odot (g u : OJet) : ℝ :=
  ⟪g.1.1,u.1.1⟫ + ⟪g.1.2.1,u.1.2.1⟫ +
  (∑ i, ⟪g.1.2.2.1 i,u.1.2.2.1 i⟫) + (∑ i, ⟪g.1.2.2.2 i,u.1.2.2.2 i⟫) +
  dot g.2.1.1 u.2.1.1 + dot g.2.1.2 u.2.1.2 +
  (∑ i, g.2.2.1.1 i * u.2.2.1.1 i) + (∑ i, g.2.2.1.2 i * u.2.2.1.2 i) +
  (∑ i, dot (g.2.2.2.1.1 i) (u.2.2.2.1.1 i)) +
  (∑ i, dot (g.2.2.2.1.2 i) (u.2.2.2.1.2 i)) +
  ∑ i, ∑ j, g.2.2.2.2 i j * u.2.2.2.2 i j

def oDensity (κ e μ s : ℝ) (j : OJet) : ℝ :=
  let X := j.1.1
  gravity κ X j.1.2.1 j.1.2.2.1 j.1.2.2.2 +
    MatterLift.orientedEnergy e μ s (q X) (inv X) (vol X) (N X) (shift X)
      j.2.1.1 j.2.1.2 j.2.2

def oObs {G : Type} (T : Shifts G) (h : ℝ) (σ : Bool) (x : G) (y : Phase G) : OJet :=
  (observeG (turn T σ) (step h σ) x y.1, (y.2.1.2 x,y.2.2.2 x),
    MatterLift.signed T h σ x y.2)

def adjDiff {G F : Type} [AddCommGroup F] [Module ℝ F] (S : Equiv.Perm G)
    (s : ℝ) (g : G → F) (x : G) : F := s⁻¹ • (g (S.symm x) - g x)

def outTail {G : Type} (T : Shifts G) (σ : Bool) (i : Axis) (x : G) :=
  if σ then x else T i x

def scatter {G : Type} (T : Shifts G) (h : ℝ) (σ : Bool) (g : G → OJet) (x : G) :
    CanonicalPoint :=
  let U := turn T σ
  let s := step h σ
  (((g x).1.2.1,
    -((g x).1.1 + ∑ i, ((2*s)⁻¹ •
      ((g ((U i).symm x)).1.2.2.1 i - (g (U i x)).1.2.2.1 i) +
      (2*s)⁻¹ • ((g ((U i).symm x)).1.2.2.2 i + (g (U i x)).1.2.2.2 i -
        (2:ℝ) • (g x).1.2.2.2 i)))),
   (fun j => (g (outTail T σ j x)).2.2.1.2 j, (g x).2.1.2),
   (fun j => let y := outTail T σ j x; -((g y).2.2.1.1 j + ∑ i, adjDiff (U i) s
               (fun z => (g z).2.2.2.2 i j - (g z).2.2.2.2 j i) y),
    -((g x).2.1.1 + ∑ i, ((g ((U i).symm x)).2.2.2.1.1 i +
      adjDiff (U i) s (fun z => (g z).2.2.2.1.2 i) x))))

def timeAxis : SpaceTime := (1,0)

def samplePhase (f : Fields) (n : ℕ) (t : ℝ) : Phase (Grid n) :=
  let z := fun x => (t,location n x)
  ((fun x => f.X (z x),fun x => f.P (z x)),
    (fun i x => edgeAverage (f.A i) (direction i) (spacing n,z x),fun x => f.φ (z x)),
    (fun i x => f.E i (z x + (spacing n/2) • direction i),fun x => f.p (z x)))

def oProfile (f : Fields) (a : SignedPoint) : OJet :=
  let s := a.1
  let z := a.2
  let link := fun i => edgeAverage (f.A i) (direction i)
  let diff := fun i j => signedQuotient (link j) (0,direction i) (s,a)
  (gravityProfile f.X f.P (z.1,s,z.2), (f.φ z,f.p z),
    (fun i => link i a, fun i => f.E i (z + (s/2) • direction i)),
    (fun i => f.φ (z + s • direction i), fun i => signedQuotient f.φ (direction i) a),
    fun i j => diff i j - diff j i)

def fullProfile (f : Fields) (p : ProfilePoint) : Jet :=
  let j := oProfile f (p.2.1,p.1,p.2.2)
  (p.2.1, j.1, j.2.1, j.2.2, (oProfile f (-p.2.1,p.1,p.2.2)).2.2)

def signedTime (f : Fields) (p : ℝ × ProfilePoint) : CanonicalPoint :=
  let z := (p.2.1,p.2.2.2)
  let mid := fun i => z + (p.2.2.1 / 2) • direction i
  ((fderiv ℝ f.X z timeAxis,fderiv ℝ f.P z timeAxis),
   (fun i => centeredAverage (fun y => fderiv ℝ (f.A i) y timeAxis) (direction i) (p.1,mid i),
    fderiv ℝ f.φ z timeAxis),
   (fun i => fderiv ℝ (f.E i) (mid i) timeAxis, fderiv ℝ f.p z timeAxis))

end EMKG.Full
