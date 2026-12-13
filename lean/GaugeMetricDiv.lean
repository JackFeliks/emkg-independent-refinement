import GaugeMetricCurrent
import GaugeMetricAlgebra

/-! The density-weighted linearized spatial Ricci tensor is a total
spatial divergence by metric compatibility. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter Metric
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Finset
variable {f : Fields} {D : SpatialConnection}

private theorem test_sum_dx {A : Axis → Scalar} (h : ∀ i, Test (A i))
    (z : SpaceTime) (a : Axis) :
    spatialD (fun p => ∑ i, A i p) z a = ∑ i, spatialD (A i) z a :=
  (Gowdy.line_derivative (Linked.sum h).left z (direction a)).unique
    (HasDerivAt.fun_sum (u:=univ) fun i _ => Gowdy.line_derivative (h i).left z (direction a))

private theorem test_sub_dx {a b : Scalar} (ha : Test a) (hb : Test b)
    (z : SpaceTime) (i : Axis) :
    spatialD (fun p => a p - b p) z i = spatialD a z i - spatialD b z i :=
  (Gowdy.line_derivative (ha.sub hb).left z (direction i)).unique
    ((Gowdy.line_derivative ha.left z (direction i)).fun_sub
      (Gowdy.line_derivative hb.left z (direction i)))

private theorem triple_rotate (A : Axis → Axis → Axis → ℝ) :
    (∑ a, ∑ i, ∑ j, A a i j) = ∑ i, ∑ j, ∑ a, A a i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem palatini_divergence (hf : RegularFields f) (hp : PeriodicFields f)
    (hD : ∀ k i j, Test (D k i j)) (ds : ∀ k i j z, D k i j z = D k j i z)
    (z : SpaceTime)
    (weight : ∀ a i j, spatialD (unitWeight f i j) z a =
      ∑ b, (spatialLeviCivita f.X b b a z * unitWeight f i j z -
        spatialLeviCivita f.X i a b z * unitWeight f b j z -
        spatialLeviCivita f.X j a b z * unitWeight f i b z)) :
    (∑ i, ∑ j, unitWeight f i j z * palatini (spatialLeviCivita f.X) D i j z) =
      ∑ a, spatialD (connectionCurrent f D a) z a := by
  have U := weight_metric_test hf hp
  have J (a i j : Axis) := ((U i j).mul (hD a i j)).sub ((U i a).mul (hD j i j))
  have L (a : Axis) : spatialD (connectionCurrent f D a) z a =
      ∑ i, ∑ j, ((spatialD (unitWeight f i j) z a * D a i j z +
        unitWeight f i j z * spatialD (D a i j) z a) -
        (spatialD (unitWeight f i a) z a * D j i j z +
        unitWeight f i a z * spatialD (D j i j) z a)) := by
    unfold connectionCurrent
    rw [test_sum_dx (fun i => Linked.sum (J a i))]
    refine sum_congr rfl fun i _ => ?_
    rw [test_sum_dx (J a i)]
    refine sum_congr rfl fun j _ => ?_
    rw [test_sub_dx ((U i j).mul (hD a i j)) ((U i a).mul (hD j i j)),
      spatialD_mul (U i j).left (hD a i j).left, spatialD_mul (U i a).left (hD j i j).left]
  let G := spatialLeviCivita f.X
  have P := palatini_products (fun i j => unitWeight f i j z) (fun i j k => G i j k z)
    (fun i j k => D i j k z) (fun i j => congrArg (vol (f.X z) * ·)
      (metric_inv_symm (f.X z) i j)) (fun k i j => levi_comm hf.X k i j z)
      (fun k i j => ds k i j z)
  have R : (∑ i, ∑ j, ∑ k, (spatialD (unitWeight f i j) z k * D k i j z -
      spatialD (unitWeight f i j) z j * D k i k z)) =
      ∑ i, ∑ j, unitWeight f i j z * ∑ k, ∑ l,
        (D k k l z * G l i j z + G k k l z * D l i j z -
        (D k j l z * G l i k z + G k j l z * D l i k z)) := by
    simp only [weight,sum_mul,← sum_sub_distrib,mul_sum]
    exact P
  have F (A : Axis → Axis → Axis → ℝ) :
      (∑ a, ∑ i, ∑ j, A a i j) = ∑ i, ∑ a, ∑ j, A a i j := sum_comm
  simp only [L,sum_sub_distrib,sum_add_distrib]
  conv_rhs =>
    lhs
    lhs
    rw [triple_rotate]
  conv_rhs =>
    lhs
    rhs
    rw [triple_rotate]
  conv_rhs =>
    rhs
    lhs
    rw [F]
  conv_rhs =>
    rhs
    rhs
    rw [F]
  unfold G at R
  simp only [sum_sub_distrib] at R
  simp only [palatini, sum_add_distrib, sum_sub_distrib, mul_add, mul_sub]
  simp only [sum_sub_distrib,mul_sub,sum_add_distrib,mul_add] at R
  simp only [mul_sum] at R ⊢
  linarith only [R]

#print axioms palatini_divergence
end EMKG.Full.Geometry.Charged.Jets.ADM
