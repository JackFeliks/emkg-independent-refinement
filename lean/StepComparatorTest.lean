import StepComparatorLift
import BracketFour

/-! Composite external tests from centered signed differences.
No interpolation of the numerical trajectory enters the definitions. -/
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

abbrev Mesh := ℝ × SpaceTime

def nodal (s : Scalar) (n : ℕ) (t : ℝ) (x : Grid n) := s (t,location n x)

def central (s : Scalar) (i : Axis) (n : ℕ) (t : ℝ) (x : Grid n) :=
  (nodal s n t (moves n i x) - nodal s n t ((moves n i).symm x)) / (2 * spacing n)

def centered (s : Scalar) (i : Axis) (p : Mesh) :=
  (signedQuotient s (direction i) p + signedQuotient s (direction i) (-p.1,p.2)) / 2

theorem centered_grid (S : Test s) (i : Axis) (x : Grid n) :
    centered s i (spacing n,t,location n x) = central s i n t x := by
  obtain ⟨P,Q⟩ := signed_sites (S.periodic trivial) n t i x
  have H := (dh n).ne'
  simp only [centered,central,nodal,signedQuotient_ne S.left _ _ _ H,
    signedQuotient_ne S.left _ _ _ (neg_ne_zero.mpr H),P,Q,smul_eq_mul]
  field_simp
  ring

@[simp] theorem centered_zero (s : Scalar) (i : Axis) (z : SpaceTime) :
    centered s i (0,z) = dx s i z := by
  simp only [centered,neg_zero,signedQuotient_zero,Jets.dx,spatialD]
  ring

structure External (q : Input → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ q
  even : ∀ r z X, q (-r,z,X) = q (r,z,X)
  periodic : ∀ r X, FieldPeriodic (fun z => q (r,z,X))

namespace External
variable {g j : Input → ℝ}

theorem scalar (S : Test s) : External (fun p => s p.2.1) :=
  ⟨S.left.comp contDiff_snd.fst,fun _ _ _ => rfl,fun _ _ => S.periodic trivial⟩

theorem diff (S : Test s) (i : Axis) :
    External (fun p => centered s i (p.1,p.2.1)) := by
  have D := signedQuotient_smooth S.left (direction i)
  have P := signedQuotient_periodic S.left (S.periodic trivial) (direction i)
  refine ⟨((D.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
    (D.comp (contDiff_fst.neg.prodMk contDiff_snd.fst))).div_const 2,?_,?_⟩
  · intro r z X
    simp [centered,add_comm]
  · intro r X t x y h
    simp only [centered,P r t x y h,P (-r) t x y h]

theorem sub (a : External g) (b : External j) :
    External (fun p => g p - j p) :=
  ⟨a.smooth.sub b.smooth,fun _ _ _ => congrArg₂ (·-·) (a.even _ _ _) (b.even _ _ _),
    fun r X t x y h => congrArg₂ (·-·) (a.periodic r X t x y h) (b.periodic r X t x y h)⟩

theorem mul (a : External g) (b : External j) :
    External (fun p => g p * j p) :=
  ⟨a.smooth.mul b.smooth,fun _ _ _ => congrArg₂ (·*·) (a.even _ _ _) (b.even _ _ _),
    fun r X t x y h => congrArg₂ (·*·) (a.periodic r X t x y h) (b.periodic r X t x y h)⟩

theorem sum {v : Axis → Input → ℝ} (a : ∀ i, External (v i)) :
    External (fun p => ∑ i, v i p) :=
  ⟨ContDiff.sum fun i _ => (a i).smooth,
    fun _ _ _ => sum_congr rfl fun i _ => (a i).even _ _ _,
    fun r X t x y h => sum_congr rfl fun i _ => (a i).periodic r X t x y h⟩

end External

def normalLift {g : Input → ℝ} (a : External g) (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (p : ∀ x, 0 < k x) : Lift where
  eval w := (k (g w),0)
  smooth := (hk.comp a.smooth).prodMk contDiff_const
  even := fun r z X => by rw [a.even]
  pos := fun _ => p _
  periodic := fun r X t x y h => Prod.ext (congrArg k (a.periodic r X t x y h)) rfl

def spatialLift {v : Axis → Input → ℝ} (a : ∀ i, External (v i)) : Lift where
  eval w := (1,fun i => v i w)
  smooth := contDiff_const.prodMk (contDiff_pi.mpr fun i => (a i).smooth)
  even := fun r z X => Prod.ext rfl (funext fun i => (a i).even r z X)
  pos := fun _ => one_pos
  periodic := fun r X t x y h =>
    Prod.ext rfl (funext fun i => (a i).periodic r X t x y h)

#print axioms centered_grid
end Comparator
end EMKG.Full.Algebra
