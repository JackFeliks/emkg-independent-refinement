import GaugeCurve

/-! Use a regular curve to evaluate the first variation along any velocity.
The lapse is frozen at the chosen slice, independently of the velocity. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 50000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

open MeasureTheory

def atTime (t : ℝ) (s : Scalar) (z : SpaceTime) := s (t,z.2)

theorem at_test (t : ℝ) (S : Test s) : Test (atTime t s) :=
  test (S.left.comp (contDiff_const.prodMk contDiff_snd))
    (fun _ x y h => S.periodic trivial t x y h)

theorem at_dt (t : ℝ) (S : Test s) (z : SpaceTime) : dt (atTime t s) z = 0 :=
  frozen_dt (at_test t S) z

theorem equal_slice {u v : Scalar} {t : ℝ} (h : ∀ x, u (t,x) = v (t,x)) :
    spatialIntegral u t = spatialIntegral v t := by simp only [spatialIntegral,h]

private theorem pair_slice {u v w y : Velocity} {t : ℝ} (L : ∀ x, u (t,x) = v (t,x))
    (Z : ∀ x, y (t,x) = physicalPart (w (t,x))) :
    symp u w t = spatialIntegral (fun z => pointOmega (v z) (y z)) t := by
  unfold symp
  apply equal_slice
  intro x
  exact congrArg₂ pointOmega (L x) (Z x).symm

private theorem freeze_integral (S : Test s) {v : Scalar} (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    spatialIntegral (dt (fun z => atTime t s z * v z)) t =
    spatialIntegral (fun z => s z * dt v z) t := by
  have E : dt (fun z => atTime t s z * v z) = fun z => atTime t s z * dt v z := by
    funext z
    rw [RateM.dt_mul (at_test t S).left hv, at_dt t S,zero_mul,zero_add]
  rw [E]
  exact equal_slice fun _ => rfl

private theorem frame_path (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (A : Test s) (P : ∀ z, 0 < s z) (t : ℝ) :
    spatialIntegral (fun z => pointOmega (flow κ e μ (normalFrame f s) z)
      (timeField (normalFrame f s) z)) t = spatialIntegral (dt (fun z => s z * H κ e μ f z)) t := by
  have D := energy_time_omega κ e μ (normalFrame_regular hf A P) (normalFrame_periodic hp A) t
  have J : continuumH κ e μ (normalFrame f s) =
      spatialIntegral (fun z => s z * H κ e μ f z) :=
    funext (normalFrame_integral hk e μ hf hp A P)
  rw [J] at D
  exact D.unique (spatialIntegral_time (A.left.mul (H_smooth κ e μ hf)) t)

private theorem pure_time (hf : RegularFields f) (S : Test s) (p : ∀ z, 0 < s z)
    (t : ℝ) (x : Spatial) :
    timeField (normalFrame f (atTime t s)) (t,x) = physicalPart (timeField f (t,x)) :=
  frozen_time (f:=f) (s:=atTime t s) (b:=fun _ _ => 0) hf
    (normalFrame_regular hf (at_test t S) (fun z => p (t,z.2))) (t,x)

private theorem pure_trace (κ e μ : ℝ) (hf : RegularFields f) (S : Test s) (p : ∀ z, 0 < s z)
    {v : Scalar} (V : Test v) (qv : ∀ z, 0 < v z) (t : ℝ)
    (E : ∀ x, s (t,x) = v (t,x)) (x : Spatial) :
    pureFlow κ e μ f s (t,x) = pureFlow κ e μ f v (t,x) := by
  have B : ∀ y, fieldValue (normalFrame f s) (t,y) = fieldValue (normalFrame f v) (t,y) := by
    intro y
    simp only [fieldValue,normalFrame,E]
  exact euler_trace κ e μ (normalFrame_regular hf S p) (normalFrame_regular hf V qv) B x

theorem lapse_path (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (p : ∀ z, 0 < s z) (t : ℝ) :
    symp (pureFlow κ e μ f s) (timeField f) t =
      spatialIntegral (fun z => s z * dt (H κ e μ f) z) t := by
  let a := atTime t s
  have P : ∀ z, 0 < a z := fun z => p (t,z.2)
  have A : Test a := at_test t S
  have E := frame_path hk e μ hf hp A P t
  have L := pure_trace κ e μ hf S p A P t (fun _ => rfl)
  have Z := pure_time hf S p t
  have U := pair_slice (u:=pureFlow κ e μ f s) (v:=pureFlow κ e μ f a)
    (w:=timeField f) (y:=timeField (normalFrame f a)) L Z
  exact (U.trans E).trans (freeze_integral S (H_smooth κ e μ hf) t)

theorem symp_trace (κ e μ : ℝ) {g : Fields} (hg : RegularFields g) (hf : RegularFields f)
    (S : Test s) (p : ∀ z, 0 < s z) {w : Velocity} {t : ℝ}
    (E : ∀ x, fieldValue g (t,x) = fieldValue f (t,x)) (V : ∀ x, timeField g (t,x) = w (t,x)) :
    symp (pureFlow κ e μ f s) w t = symp (pureFlow κ e μ g s) (timeField g) t := by
  have W : ∀ x, fieldValue (normalFrame g s) (t,x) = fieldValue (normalFrame f s) (t,x) := by
    intro x
    have X : g.X (t,x) = f.X (t,x) := congrArg (fun u => u.1.1) (E x)
    have D : g.P (t,x) = f.P (t,x) := congrArg (fun u => u.1.2) (E x)
    have M := congrArg (fun u => u.2) (E x)
    exact Prod.ext (Prod.ext (by simp [normalFrame,fieldValue,X])
      (by simp [normalFrame,fieldValue,piPure,D])) M
  have L (x) : pureFlow κ e μ g s (t,x) = pureFlow κ e μ f s (t,x) :=
    euler_trace κ e μ (normalFrame_regular hg S p) (normalFrame_regular hf S p) W x
  unfold symp
  apply equal_slice
  intro x
  rw [L,V]

theorem dx_integrate {v w : Scalar} (V : Test v) (W : Test w) (i : Axis) (t : ℝ) :
    spatialIntegral (fun z => v z * dx w i z) t =
      -spatialIntegral (fun z => dx v i z * w z) t := by
  have E := spatialIntegral_spatialD _ (V.mul W).left ((V.mul W).periodic trivial) i t
  have U : (fun z => spatialD (fun z => v z * w z) z i) =
      fun z => dx v i z * w z + v z * dx w i z := funext (product_dx V.left W.left i)
  rw [U] at E
  unfold dx at E
  rw [spatialIntegral_add ((V.spatial i).mul W).left.continuous
    (V.mul (W.spatial i)).left.continuous] at E
  exact eq_neg_of_add_eq_zero_right E

#print axioms lapse_path
#print axioms symp_trace

end ADM

end EMKG.Full.Geometry.Charged.Jets
