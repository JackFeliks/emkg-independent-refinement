import FrameContraction

/-! The contracted Gauss identity for the full inverse Legendre map. -/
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


theorem inv_swap (f : Fields) (i j : Axis) (z : SpaceTime) :
    inv (f.X z) i j = inv (f.X z) j i :=
  congrFun (congrFun (show ((q (f.X z))⁻¹)ᵀ = (q (f.X z))⁻¹ by
    rw [Matrix.transpose_nonsing_inv,q_symmetric]) j) i

theorem raised_eq (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (m i : Axis) :
    raisedSecond f m i z = shape (f.X z) (admK κ f z) i m := by
  rw [raisedSecond,shape,Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [second_eq hf H P,inv_swap f m a,mul_comm]
  rfl

theorem intrinsic_trace (f : Fields) (j k : Axis) (z : SpaceTime) :
    (∑ i, (iterSpace f i i j k z - iterSpace f i j i k z)) =
    spatialRicci (intrinsic f) k j z := by
  have E (a b c) : intrinsic f a b c = intrinsic f a c b := Cov.csym f a b c
  rw [spatialRicci]
  refine sum_congr rfl fun i _ => ?_
  simp only [iterSpace,ricciProduct,E i j k,E i i k,dx,sum_sub_distrib]
  have A : (∑ b, intrinsic f i i b z * intrinsic f b j k z) =
      ∑ b, intrinsic f i i b z * intrinsic f b k j z :=
    sum_congr rfl fun b _ => by rw [E b j k]
  have B : (∑ b, intrinsic f i j b z * intrinsic f b i k z) =
      ∑ b, intrinsic f i j b z * intrinsic f b k i z :=
    sum_congr rfl fun b _ => by rw [E b i k]
  rw [A,B]
  ring

theorem gauss_trace (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) (j k : Axis) :
    let K := admK κ f z
    let B := shape (f.X z) K
    (∑ i, (R4 f (some i) (some j) z (some i) (some k) +
      beta f i z * R4 f (some i) (some j) z none (some k))) =
    spatialRicci (intrinsic f) k j z +
      (B.trace * K j k - ∑ i, B j i * K i k) := by
  dsimp only
  simp only [R4,gauss hf,raised_eq hf H P,second_eq hf H P,sum_add_distrib,
    intrinsic_trace]
  simp only [sum_sub_distrib,← sum_mul]
  rfl

theorem normal_einstein (hf : RegularFields f) (H : timeField f z = flow κ e μ f z)
    (P : primaryZero f z) :
    let B := shape (f.X z) (admK κ f z)
    spatialScalar f.X z + B.trace^2 - (B*B).trace =
      -2 * (E4 f none none z - ∑ j, beta f j z * E4 f none (some j) z) := by
  let K := admK κ f z
  let B := shape (f.X z) K
  let Y := inv (f.X z)
  have D (a j : Axis) : (∑ k, Y k j * K a k) = B a j :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have E (j : Axis) : (∑ k, Y k j * (B.trace * K j k - ∑ i, B j i * K i k)) =
      B.trace * B j j - (B * B) j j := by
    simp only [mul_sub,sum_sub_distrib,mul_sum]
    rw [sum_comm (f:=fun k i => Y k j * (B j i * K i k)),Matrix.mul_apply]
    have F (a : Axis) (r : ℝ) : ∑ k, Y k j * (r * K a k) = r * B a j := by
      rw [← D a j,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [F]
  have A : (∑ k, ∑ j, Y k j * (B.trace * K j k - ∑ i, B j i * K i k)) =
      B.trace ^ 2 - (B * B).trace := by
    rw [sum_comm]
    simp only [E,sum_sub_distrib,← mul_sum,sq]
    rfl
  rw [← tangent_einstein hf,tangentTrace]
  simp only [gauss_trace hf H P,mul_add,sum_add_distrib]
  change spatialScalar f.X z + B.trace^2 - (B*B).trace = spatialScalar f.X z +
    ∑ k, ∑ j, Y k j * (B.trace * K j k - ∑ i, B j i * K i k)
  rw [A]
  ring

#print axioms normal_einstein
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
