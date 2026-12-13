import ConstraintIdeal

/-! Spatially integrated-by-parts ADM bracket target on a single slice.
The implication from this target is checked separately. No zero values
of the gravitational or primary constraints are among the test conditions. -/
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

def normalRate (κ e μ : ℝ) (f : Fields) : Scalar := fun z =>
  ∑ i, (dx (fun y => beta f i y * H κ e μ f y) i z +
    dx (lapse f) i z * raised κ e f i z +
    dx (fun y => lapse f y * raised κ e f i y) i z)

def tangentRate (κ e μ : ℝ) (f : Fields) (i : Axis) : Scalar := fun z =>
  dx (lapse f) i z * H κ e μ f z +
    ∑ j, (dx (beta f j) i z * M κ e f j z +
      dx (fun y => beta f j y * M κ e f i y) j z)

/-- The Euler and Gauss equations are tested at one time, everywhere in space. -/
def Instant (κ e μ : ℝ) (f : Fields) (t : ℝ) : Prop :=
  ∀ x : Spatial, timeField f (t,x) = flow κ e μ f (t,x) ∧ continuumGauss e f (t,x) = 0

def ModDriver (κ e μ : ℝ) (f : Fields) (u v : Scalar) : Prop :=
  ∃ r : Scalar, Driver f r ∧ ∀ t, Instant κ e μ f t →
    ∀ x : Spatial, dt u (t,x) = v (t,x) + r (t,x)

/-- Remaining off-shell target. The witnesses for all slices must be smooth
expressions generated from primary momenta by finitely many spatial operations. -/
structure Brackets (κ e μ : ℝ) (f : Fields) : Prop where
  lapseMomentum : ModDriver κ e μ f (πN f) (fun z => (-1:ℝ) * H κ e μ f z)
  shiftMomentum : ∀ i, ModDriver κ e μ f (πB f i) (fun z => (-1:ℝ) * M κ e f i z)
  normal : ModDriver κ e μ f (H κ e μ f) (normalRate κ e μ f)
  tangential : ∀ i, ModDriver κ e μ f (M κ e f i) (tangentRate κ e μ f i)

theorem lapse_smooth (hf : RegularFields f) : ContDiff ℝ ∞ (lapse f) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_N hf.X.contDiffAt
theorem beta_smooth (hf : RegularFields f) (i : Axis) : ContDiff ℝ ∞ (beta f i) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_shift hf.X.contDiffAt i
theorem πN_smooth (hf : RegularFields f) : ContDiff ℝ ∞ (πN f) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_N hf.P.contDiffAt
theorem πB_smooth (hf : RegularFields f) (i : Axis) : ContDiff ℝ ∞ (πB f i) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_shift hf.P.contDiffAt i
theorem H_smooth (κ e μ : ℝ) (hf : RegularFields f) : ContDiff ℝ ∞ (H κ e μ f) :=
  ((volume_smooth hf).neg.div_const κ).mul (hamC_smooth κ e μ hf)
theorem M_smooth (κ e : ℝ) (hf : RegularFields f) (i : Axis) : ContDiff ℝ ∞ (M κ e f i) :=
  (((contDiff_const (c:=(-2:ℝ))).mul (volume_smooth hf)).div_const κ).mul (momC_smooth κ e i hf)

structure Vanish (κ e μ : ℝ) (f : Fields) (n : ℕ) : Prop where
  normal : Z n (H κ e μ f)
  tangential : ∀ i, Z n (M κ e f i)
  lapseMomentum : Z n (πN f)
  shiftMomentum : ∀ i, Z n (πB f i)

namespace Vanish
variable {n : ℕ} (a : Vanish κ e μ f n)
include a

theorem upper (hf : RegularFields f) (i : Axis) : Z n (raised κ e f i) :=
  Z.sum (v:=fun j z => inv (f.X z) i j * M κ e f j z) fun j =>
    Z.mul (contDiff_iff_contDiffAt.mpr fun z => cd_inv hf.X.contDiffAt (hf.det z) i j)
      (a.tangential j)

theorem normal_rate (hf : RegularFields f) : Z n (normalRate κ e μ f) := by
  unfold normalRate
  apply Z.sum
  intro i
  exact (((Z.mul (beta_smooth hf i) a.normal).spatial i).add
    (Z.mul (smooth_dx (lapse_smooth hf) i) (a.upper hf i))).add
      ((Z.mul (lapse_smooth hf) (a.upper hf i)).spatial i)

theorem tangent_rate (hf : RegularFields f) (i : Axis) : Z n (tangentRate κ e μ f i) := by
  unfold tangentRate
  apply Z.add (Z.mul (smooth_dx (lapse_smooth hf) i) a.normal)
  apply Z.sum
  intro j
  exact (Z.mul (smooth_dx (beta_smooth hf j) i) (a.tangential j)).add
    ((Z.mul (beta_smooth hf j) (a.tangential i)).spatial j)

theorem advance {u v : Scalar} (ht : 0 < T) (hu : ContDiff ℝ ∞ u)
    (Q : ModDriver κ e μ f u v) (E : ∀ t ∈ Ioo 0 T, Instant κ e μ f t)
    (init : ∀ x : Spatial, u (0,x)=0) (V : Z n v) : Z (n+1) u := by
  obtain ⟨r,R,B⟩ := Q
  exact Z.next ht hu init (V.add (R.zero_of a.lapseMomentum a.shiftMomentum))
    (fun t h => B t (E t h))

theorem step (ht : 0 < T) (hf : RegularFields f) (Q : Brackets κ e μ f)
    (E : ∀ t ∈ Ioo 0 T, Instant κ e μ f t)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) :
    Vanish κ e μ f (n+1) := by
  refine ⟨a.advance ht (H_smooth κ e μ hf) Q.normal E ?_ (a.normal_rate hf),
    fun i => a.advance ht (M_smooth κ e hf i) (Q.tangential i) E ?_ (a.tangent_rate hf i),
    a.advance ht (πN_smooth hf) Q.lapseMomentum E (fun x => (init x).2.1)
      (Z.mul contDiff_const a.normal),
    fun i => a.advance ht (πB_smooth hf i) (Q.shiftMomentum i) E (fun x => (init x).2.2 i)
      (Z.mul contDiff_const (a.tangential i))⟩
  · intro x
    simp only [H,(init x).1.1,mul_zero]
  · intro x
    simp only [M,(init x).1.2,mul_zero]

end Vanish

theorem simultaneous (ht : 0 < T) (hf : RegularFields f) (Q : Brackets κ e μ f)
    (E : ∀ t ∈ Ioo 0 T, Instant κ e μ f t)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) (n : ℕ) :
    Vanish κ e μ f n := by
  induction n with
  | zero =>
    have F (u : Scalar) (h : ContDiff ℝ ∞ u) : Z 0 u :=
      ⟨h,contDiff_const,fun _ hk => (Nat.not_lt_zero _ hk).elim,False.elim⟩
    exact ⟨F _ (H_smooth κ e μ hf),fun i => F _ (M_smooth κ e hf i),
      F _ (πN_smooth hf),fun i => F _ (πB_smooth hf i)⟩
  | succ n ih => exact ih.step ht hf Q E init

#print axioms simultaneous

end ADM

end EMKG.Full.Geometry.Charged.Jets
