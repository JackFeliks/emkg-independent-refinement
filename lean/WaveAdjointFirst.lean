import WaveRegular
import WaveCombineCalc
import GaugePath

/-! Formal adjoint on periodic slices for arbitrary first-order test operators.
In the induction the multiplier of the primary momentum varies, allowing
arbitrarily nested smooth coefficients. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset MeasureTheory
variable {f : Fields} {s c : Scalar}
namespace WaveAdjoint

theorem negative (S : Test s) : Test (fun z => -s z) := by
  simpa only [neg_one_mul] using (Linked.const (-1)).mul S

theorem integral_negate (s : Scalar) (t : ℝ) :
    spatialIntegral (fun z => -s z) t = -spatialIntegral s t :=
  integral_neg _

theorem finite_test {ι : Type} [Fintype ι] {w : ι → Scalar} (W : ∀ i, Test (w i)) :
    Test (fun z => ∑ i, w i z) := by
  classical
  suffices ∀ I : Finset ι, Test (fun z => ∑ i ∈ I, w i z) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Linked.const _
  | @insert i I h ih => simp only [sum_insert h]; exact (W i).add ih

theorem finite_lower {ι : Type} [Fintype ι] {w : ι → Scalar} (W : ∀ i, Lower f (w i)) :
    Lower f (fun z => ∑ i, w i z) := by
  classical
  suffices ∀ I : Finset ι, Lower f (fun z => ∑ i ∈ I, w i z) from this _
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Lower.zero
  | @insert i I h ih => simp only [sum_insert h]; exact (W i).add ih

theorem finite_integral {ι : Type} [Fintype ι] {w : ι → Scalar} (W : ∀ i, Test (w i))
    (t : ℝ) :
    spatialIntegral (fun z => ∑ i, w i z) t = ∑ i, spatialIntegral (w i) t :=
  integral_finsetSum univ (f := fun i x => w i (t,x))
    (fun i _ => spatialIntegrable (W i).left.continuous t)

theorem weighted (hf : RegularFields f) (hp : PeriodicFields f) (a : Option Axis)
    {u : Scalar → Scalar} (U : FirstOp u) (C : Test c) :
    ∃ r : Scalar, Lower f r ∧ Test r ∧ ∀ s, Test s → ∀ t,
      spatialIntegral (fun z => c z * prim f a z * u s z) t =
      spatialIntegral (fun z => s z * r z) t := by
  have P := prim_test hf hp a
  induction U generalizing c with
  | zero =>
    exact ⟨0,Lower.zero,Linked.const 0,fun _ _ _ => by simp⟩
  | val =>
    exact ⟨_,Lower.mul C.left (Lower.val a),C.mul P,fun s _ _ =>
      congrArg (fun w => spatialIntegral w _) (funext fun z => mul_comm _ (s z))⟩
  | space i =>
    have H : Lower f (dx (fun z => c z * prim f a z) i) := by
      rw [funext (product_dx C.left P.left i)]
      exact (Lower.mul (smooth_dx C.left i) (Lower.val a)).add
        (Lower.mul C.left (Lower.space a i))
    refine ⟨_,H.neg,negative ((C.mul P).spatial i),?_⟩
    intro s S t
    rw [dx_integrate (C.mul P) S i t,← integral_negate]
    apply congrArg (fun w => spatialIntegral w t)
    funext z
    ring
  | @add u v U V A B =>
    obtain ⟨r,R,M,X⟩ := A C
    obtain ⟨w,W,N,Y⟩ := B C
    refine ⟨_,R.add W,M.add N,?_⟩
    intro s S t
    simp only [mul_add]
    rw [spatialIntegral_add ((C.mul P).mul (U.test S)).left.continuous
        ((C.mul P).mul (V.test S)).left.continuous,
      spatialIntegral_add (S.mul M).left.continuous (S.mul N).left.continuous,
      X s S,Y s S]
  | @mul d u D _ A =>
    obtain ⟨r,R,M,X⟩ := A (C.mul D)
    refine ⟨_,R,M,?_⟩
    intro s S t
    rw [← X s S]
    apply congrArg (fun w => spatialIntegral w t)
    funext z
    ring
  | @congr u v _ E A =>
    obtain ⟨r,R,M,X⟩ := A C
    exact ⟨_,R,M,fun s S t => by rw [← funext (E s S)]; exact X s S t⟩

theorem first (hf : RegularFields f) (hp : PeriodicFields f)
    (u : Option Axis → Scalar → Scalar) (U : ∀ b, FirstOp (u b)) :
    ∃ r : Scalar, Lower f r ∧ Test r ∧ ∀ s, Test s → ∀ t,
      spatialIntegral (fun z => ∑ b, prim f b z * u b s z) t =
      spatialIntegral (fun z => s z * r z) t := by
  choose r R M X using fun b => weighted hf hp b (U b) (Linked.const 1)
  refine ⟨_,finite_lower R,finite_test M,?_⟩
  intro s S t
  simp only [mul_sum]
  rw [finite_integral (fun b => (prim_test hf hp b).mul ((U b).test S)),
    finite_integral (fun b => S.mul (M b))]
  exact sum_congr rfl fun b _ => by simpa only [one_mul] using X b s S t

#print axioms first
end WaveAdjoint

end EMKG.Full.Geometry.Charged.Jets.ADM
