import FrameRate
import FrameNormal

/-! The spatial Ricci evolution equation from four-dimensional
Levi-Civita curvature. The slab form includes both endpoints without
extending the equations beyond the slab. -/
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


theorem square_symm (κ : ℝ) (f : Fields) (z : SpaceTime) (i j : Axis) :
    (shape (f.X z) (admK κ f z) * admK κ f z) j i =
    (shape (f.X z) (admK κ f z) * admK κ f z) i j := by
  let B := shape (f.X z) (admK κ f z)
  have E : (B * admK κ f z)ᵀ = B * admK κ f z := by
    simp only [B,shape,Matrix.transpose_mul,Matrix.transpose_nonsing_inv,
      Planar.admK_symmetric,q_symmetric,Matrix.mul_assoc]
  exact congrFun (congrFun E i) j

theorem normal_adm (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (i j : Axis)
    (A : adv f (secondForm f j i) z = adv f (VacuumTrace.k κ f i j) z) :
    lapse f z * normalRect f i j z =
    normalK κ f i j z - lapse f z * (shape (f.X z) (admK κ f z) * admK κ f z) i j -
      Cov.hess f (lapse f) i j z := by
  let K := admK κ f z
  let B := shape (f.X z) K
  have E (a b : Axis) : admK κ f z a b = admK κ f z b a :=
    congrFun (congrFun (Planar.admK_symmetric κ f z) b) a
  have D : (∑ b, secondForm f j b z * (dx (beta f b) i z + lapse f z * raisedSecond f b i z)) =
      (∑ b, dx (beta f b) i z * K b j) + lapse f z * (B * K) i j := by
    rw [Matrix.mul_apply,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [second_eq hf H P,raised_eq hf H P,E j b]
    unfold B K
    ring
  have C : (∑ b, dx (beta f b) j z * secondForm f b i z) =
      ∑ b, dx (beta f b) j z * K i b := by
    exact sum_congr rfl fun b _ => congrArg (dx (beta f b) j z * ·)
      ((second_eq hf H P b i).trans (E b i))
  rw [normal_geometric hf,A,D,C,normalK,sum_add_distrib]
  unfold B K VacuumTrace.k
  ring

theorem ricci_trace (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (i j : Axis) :
    let K := admK κ f z
    let B := shape (f.X z) K
    covariantRicci (LC f) z (some i) (some j) =
      spatialRicci (intrinsic f) i j z + B.trace * K i j -
        (B * K) i j + normalRect f i j z := by
  have D := gauss_trace hf H P j i
  dsimp only at D
  rw [sum_add_distrib] at D
  have E : admK κ f z j i = admK κ f z i j :=
    congrFun (congrFun (Planar.admK_symmetric κ f z) i) j
  rw [E,← Matrix.mul_apply,square_symm κ f z i j] at D
  rw [covariantRicci,Fintype.sum_option]
  dsimp only
  unfold normalRect R4
  unfold R4 at D
  linarith only [D]

theorem spatial_ricci_at (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (i j : Axis)
    (A : adv f (secondForm f j i) z = adv f (VacuumTrace.k κ f i j) z) :
    let K := admK κ f z
    let B := shape (f.X z) K
    lapse f z * covariantRicci (LC f) z (some i) (some j) =
      lapse f z * (spatialRicci (intrinsic f) i j z + B.trace * K i j -
        2 * (B * K) i j) + normalK κ f i j z - Cov.hess f (lapse f) i j z := by
  dsimp only
  rw [ricci_trace hf H P,mul_add,normal_adm hf H P i j A]
  ring

theorem spatial_ricci {T : ℝ} (ht : 0 < T) (hf : RegularFields f)
    (H : ∀ t ∈ Icc 0 T, ∀ x, timeField f (t,x) = flow κ e μ f (t,x))
    (P : ∀ t ∈ Icc 0 T, ∀ x, primaryZero f (t,x))
    (t : ℝ) (h : t ∈ Icc 0 T) (x : Spatial) (i j : Axis) :
    let z := (t,x)
    let K := admK κ f z
    let B := shape (f.X z) K
    lapse f z * covariantRicci (LC f) z (some i) (some j) =
      lapse f z * (spatialRicci (intrinsic f) i j z + B.trace * K i j -
        2 * (B * K) i j) + normalK κ f i j z - Cov.hess f (lapse f) i j z := by
  apply spatial_ricci_at hf (H t h x) (P t h x)
  rw [VacuumTrace.ksym κ f i j]
  exact WCalc.slab ht hf (second_smooth hf j i) (admK_smooth κ hf j i)
    (fun s hs y => second_eq hf (H s hs y) (P s hs y) j i) t h x

#print axioms spatial_ricci
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
