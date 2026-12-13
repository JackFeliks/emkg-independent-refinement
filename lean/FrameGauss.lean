import FrameWeingarten

/-! The two spatial projections of the actual four-dimensional
curvature, prior to imposing any field equations. The orientation
is R(i,j) = [∇ᵢ,∇ⱼ] as in Subsidiary.curvatureForm. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Set Physical Finset ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields}
open Subsidiary
variable {κ e μ : ℝ} {z : SpaceTime}


abbrev intrinsic (f : Fields) := spatialLeviCivita f.X

def iterConn (f : Fields) (a : Index) (i j k : Axis) (z : SpaceTime) :=
  dx (lcEntry f a j k) i z + normalChange f a i z * lcEntry f none j k z +
    ∑ b, lcEntry f a i b z * intrinsic f b j k z

def iterSpace (f : Fields) (m i j k : Axis) (z : SpaceTime) :=
  dx (intrinsic f m j k) i z + ∑ b, intrinsic f m i b z * intrinsic f b j k z

def iterNormal (f : Fields) (K : Axis → Axis → Scalar) (i j k : Axis) (z : SpaceTime) :=
  dx (K j k) i z + ∑ b, K i b z * intrinsic f b j k z

def raisedSecond (f : Fields) (m i : Axis) (z : SpaceTime) :=
  ∑ a, inv (f.X z) m a * secondForm f i a z

theorem entry_space (hf : RegularFields f) (m i j : Axis) :
    intrinsic f m i j = fun w =>
      lcEntry f (some m) i j w + beta f m w * lcEntry f none i j w :=
  funext fun w => (lc_spatial hf m i j w).symm

theorem iter_lc (hf : RegularFields f) (a : Index) (i j k : Axis) (z : SpaceTime) :
    iterConn f a i j k z = md (some i) (LC f (some j)) z a (some k) +
      (LC f (some i) z * LC f (some j) z) a (some k) := by
  have E : md (some i) (LC f (some j)) z a (some k) = dx (lcEntry f a j k) i z :=
    coordD_fderiv (some i) ((entry_smooth hf a j k).differentiable (by simp)) z
  have A : (∑ b, lcEntry f a i b z * intrinsic f b j k z) =
      (∑ b, lcEntry f a i b z * lcEntry f (some b) j k z) +
      (∑ b, beta f b z * lcEntry f a i b z) * lcEntry f none j k z := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [entry_space hf]
    ring
  rw [iterConn,A,E,Matrix.mul_apply,Fintype.sum_option]
  unfold normalChange lcEntry
  ring

theorem curvature_entry (hf : RegularFields f) (a : Index) (i j k : Axis) (z : SpaceTime) :
    curvatureForm (LC f) (some i) (some j) z a (some k) =
    iterConn f a i j k z - iterConn f a j i k z := by
  simp only [iter_lc hf,curvatureForm,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Matrix.add_apply,
    Matrix.sub_apply]
  ring

theorem iter_normal (hf : RegularFields f) (i j k : Axis) (z : SpaceTime) :
    lapse f z * iterConn f none i j k z = iterNormal f (secondForm f) i j k z := by
  unfold iterNormal secondForm
  simp only [iterConn,product_dx (lapse_smooth hf) (entry_smooth hf none j k),
    mul_add,mul_sum,← mul_assoc,normal_change_time hf]
  ring

theorem iter_tangent (hf : RegularFields f) (m i j k : Axis) (z : SpaceTime) :
    iterConn f (some m) i j k z + beta f m z * iterConn f none i j k z =
    iterSpace f m i j k z + raisedSecond f m i z * secondForm f j k z := by
  have D : dx (intrinsic f m j k) i z =
      dx (lcEntry f (some m) j k) i z + (dx (beta f m) i z * lcEntry f none j k z +
        beta f m z * dx (lcEntry f none j k) i z) := by
    rw [entry_space hf,sum_dx (entry_smooth hf (some m) j k)
      ((beta_smooth hf m).mul (entry_smooth hf none j k)),
      product_dx (beta_smooth hf m) (entry_smooth hf none j k)]
  have S : (∑ b, intrinsic f m i b z * intrinsic f b j k z) =
      (∑ b, lcEntry f (some m) i b z * intrinsic f b j k z) +
        beta f m z * (∑ b, lcEntry f none i b z * intrinsic f b j k z) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [entry_space hf m i b]
    ring
  have W : raisedSecond f m i z * secondForm f j k z =
      (normalChange f (some m) i z + beta f m z * normalChange f none i z -
        dx (beta f m) i z) * lcEntry f none j k z := by
    rw [normal_change_space hf,raisedSecond,secondForm]
    ring
  rw [iterSpace,D,S,W,iterConn,iterConn]
  ring

theorem codazzi (hf : RegularFields f) (i j k : Axis) (z : SpaceTime) :
    lapse f z * curvatureForm (LC f) (some i) (some j) z none (some k) =
    iterNormal f (secondForm f) i j k z - iterNormal f (secondForm f) j i k z := by
  rw [curvature_entry hf,mul_sub,iter_normal hf,iter_normal hf]

theorem gauss (hf : RegularFields f) (m i j k : Axis) (z : SpaceTime) :
    curvatureForm (LC f) (some i) (some j) z (some m) (some k) +
      beta f m z * curvatureForm (LC f) (some i) (some j) z none (some k) =
    (iterSpace f m i j k z - iterSpace f m j i k z) +
      (raisedSecond f m i z * secondForm f j k z - raisedSecond f m j z * secondForm f i k z) := by
  rw [curvature_entry hf,curvature_entry hf]
  linear_combination iter_tangent hf m i j k z - iter_tangent hf m j i k z

#print axioms codazzi
#print axioms gauss
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
