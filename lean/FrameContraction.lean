import FrameGauss

/-! Tangential traces of four-dimensional curvature. The two
antisymmetries of the raised spacetime curvature convert the traces
directly into the time row of the actual mixed Einstein tensor. -/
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


abbrev U4 (f : Fields) := raisedCurvature (LC f) (co f)
abbrev R4 (f : Fields) := curvatureForm (LC f)
abbrev E4 (f : Fields) := einsteinOf (metric f) (co f)

theorem upper_swap (hf : RegularFields f) (a b c d : Index) (z : SpaceTime) :
    U4 f a b z c d = -U4 f a b z d c :=
  congrArg (fun M : EndField => M z d c)
    (raised_skew_upper (lc_smooth hf) (co_smooth hf) (co_parallel hf) (co_symm hf) a b)

theorem lower_swap (f : Fields) (a b c d : Index) (z : SpaceTime) :
    U4 f a b z c d = -U4 f b a z c d :=
  congrArg (fun M : EndField => M z c d) (raised_skew_lower (LC f) (co f) a b)

theorem double_swap (hf : RegularFields f) (a b c d : Index) (z : SpaceTime) :
    U4 f a b z c d = U4 f b a z d c := by
  rw [upper_swap hf a b c d,lower_swap f a b d c,neg_neg]

theorem upper_repeat (hf : RegularFields f) (a b c : Index) (z : SpaceTime) :
    U4 f a b z c c = 0 := by linarith only [upper_swap hf a b c c z]

theorem shift_upper (f : Fields) (a b c : Index) (j : Axis) (z : SpaceTime) :
    (∑ k, inv (f.X z) k j * R4 f a b z c (some k)) =
    U4 f a b z c (some j) + beta f j z * U4 f a b z c none := by
  change _ = (∑ d, R4 f a b z c d * co f z d (some j)) +
    beta f j z * ∑ d, R4 f a b z c d * co f z d none
  rw [mul_sum,← sum_add_distrib,Fintype.sum_option]
  have E : R4 f a b z c none * co f z none (some j) +
      beta f j z * (R4 f a b z c none * co f z none none) = 0 := by
    simp only [co]
    ring
  rw [E,zero_add]
  refine sum_congr rfl fun k _ => ?_
  simp only [co]
  ring

theorem E4_time (hf : RegularFields f) (z : SpaceTime) :
    E4 f none none z =
    -(∑ i : Axis, ∑ j : Axis, U4 f (some i) (some j) z (some i) (some j))/2 := by
  have E (j : Axis) : mixedRicci (U4 f) (some j) (some j) z =
      U4 f (some j) none z (some j) none +
      ∑ i, U4 f (some i) (some j) z (some i) (some j) := by
    rw [mixedRicci,Fintype.sum_option,double_swap hf none (some j) none (some j)]
  have D : mixedRicci (U4 f) none none z = ∑ a, U4 f (some a) none z (some a) none := by
    rw [mixedRicci,Fintype.sum_option,upper_repeat hf,zero_add]
  change mixedRicci (U4 f) none none z - traceTensor
    (fun w => scalarRicci (U4 f) w / 2) none none z = _
  rw [traceTensor,if_pos rfl,scalarRicci,Fintype.sum_option,D]
  simp only [E,sum_add_distrib]
  rw [sum_comm (f:=fun j i => U4 f (some i) (some j) z (some i) (some j))]
  ring

theorem E4_space (hf : RegularFields f) (j : Axis) (z : SpaceTime) :
    E4 f none (some j) z = ∑ i, U4 f (some i) (some j) z (some i) none := by
  change mixedRicci (U4 f) none (some j) z - traceTensor
    (fun w => scalarRicci (U4 f) w / 2) none (some j) z = _
  rw [traceTensor,if_neg (by simp),mixedRicci,Fintype.sum_option,upper_repeat hf,zero_add]
  exact sub_zero _

def tangentTrace (f : Fields) (z : SpaceTime) :=
  ∑ k, ∑ j, inv (f.X z) k j * ∑ i,
    (R4 f (some i) (some j) z (some i) (some k) +
      beta f i z * R4 f (some i) (some j) z none (some k))

theorem tangent_einstein (hf : RegularFields f) (z : SpaceTime) :
    tangentTrace f z = -2 * (E4 f none none z - ∑ j, beta f j z * E4 f none (some j) z) := by
  let W (i j : Axis) := U4 f (some i) (some j) z (some i) (some j)
  let B (i j : Axis) := beta f j z * U4 f (some i) (some j) z (some i) none
  have E (i j : Axis) : (∑ k, inv (f.X z) k j *
      (R4 f (some i) (some j) z (some i) (some k) +
        beta f i z * R4 f (some i) (some j) z none (some k))) = W i j + B i j + B j i := by
    simp only [mul_add,mul_left_comm (inv _ _ _) (beta f i z),sum_add_distrib,← mul_sum,
      shift_upper,upper_repeat hf,mul_zero,add_zero]
    rw [double_swap hf (some i) (some j) none (some j)]
  have D : tangentTrace f z = ∑ j, ∑ i, (W i j + B i j + B j i) := by
    rw [tangentTrace,sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => E i j
  have A (j : Axis) : beta f j z * E4 f none (some j) z = ∑ i, B i j := by
    rw [E4_space hf,mul_sum]
  have T : E4 f none none z = -(∑ i, ∑ j, W i j)/2 := E4_time hf z
  rw [D,T]
  simp only [A,sum_add_distrib]
  rw [sum_comm (f:=fun j i => W i j),sum_comm (f:=fun j i => B i j)]
  ring

theorem normal_trace (hf : RegularFields f) (j : Axis) (z : SpaceTime) :
    (∑ i, ∑ k, inv (f.X z) k i * (lapse f z * R4 f (some i) (some j) z none (some k))) =
    -lapse f z * E4 f none (some j) z := by
  rw [E4_space hf,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_left_comm (inv _ _ _) (lapse f z),← mul_sum,shift_upper,upper_repeat hf,
    mul_zero,add_zero]
  rw [upper_swap hf (some i) (some j) none (some i)]
  ring

#print axioms tangent_einstein
#print axioms normal_trace
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
