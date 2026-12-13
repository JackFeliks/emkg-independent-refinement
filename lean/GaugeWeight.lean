import GaugeCovInverse
/-! Spatial metric compatibility in both index positions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

open Finset
namespace Cov

theorem lower_chr (hf : RegularFields f) (z : SpaceTime) (l i j : Axis) :
    ∑ k, g f l k z * chr f k i j z = low f l i j z / 2 := by
  have E (k : Axis) : chr f k i j z = (∑ a, y f k a z * low f a i j z)/2 := rfl
  simp only [E,← mul_div_assoc,← sum_div,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,gy hf]
  simp [δ]

theorem lower_compat (hf : RegularFields f) (z : SpaceTime) (m i j : Axis) :
    dx (g f i j) m z =
      (∑ l, g f i l z * chr f l m j z) + ∑ l, g f j l z * chr f l m i z := by
  rw [lower_chr hf,lower_chr hf]
  unfold low
  rw [gsym f j i]
  ring

theorem upper_compat (hf : RegularFields f) (z : SpaceTime) (m i j : Axis) :
    dx (y f i j) m z = -(∑ l, chr f i m l z * y f l j z) -
      ∑ l, chr f j m l z * y f i l z := by
  have L (k : Axis) :
      ∑ a, dx (y f i a) m z * g f a k z =
        -(∑ a, y f i a z * dx (g f a k) m z) := by
    have H := xsum (fun a w => y f i a w*g f a k w)
      (fun a => (ys hf i a).mul (gs hf a k)) m z
    have E : (fun w => ∑ a, y f i a w*g f a k w) = fun _ => δ i k :=
      funext fun _ => yg hf _ _ _
    rw [E,show dx (fun _ => δ i k) m z = 0 by simp [dx,spatialD]] at H
    simp only [fun a => product_dx (ys hf i a) (gs hf a k),sum_add_distrib] at H
    exact eq_neg_of_add_eq_zero_left H.symm
  have K (a : Axis) : ∑ k, dx (g f a k) m z * y f k j z =
      (∑ k, (∑ l, g f a l z * chr f l m k z) * y f k j z) + chr f j m a z := by
    simp only [fun k => lower_compat hf z m a k,add_mul,sum_add_distrib]
    congr 1
    simp only [sum_mul]
    rw [sum_comm]
    simp only [show ∀ l k, g f k l z * chr f l m a z * y f k j z =
        chr f l m a z * (y f j k z * g f k l z) from by
          intro l k
          have hi : ((q (f.X z))⁻¹).transpose = (q (f.X z))⁻¹ := by
            rw [Matrix.transpose_nonsing_inv,q_symmetric]
          have Y : y f k j z = y f j k z := congrFun (congrFun hi j) k
          rw [Y]; ring,← mul_sum,yg hf]
    simp [δ]
  rw [contract hf z _ _ L j]
  simp only [neg_mul, sum_neg_distrib, sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,K,mul_add,sum_add_distrib,neg_add]
  rw [← sub_eq_add_neg]
  congr 2
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← sum_mul,yg hf]
  simp [δ]
  funext l
  exact mul_comm _ _

end Cov

theorem unitWeight_connection (hf : RegularFields f) (z : SpaceTime) (a i j : Axis) :
    spatialD (unitWeight f i j) z a =
      ∑ b, (spatialLeviCivita f.X b b a z * unitWeight f i j z -
        spatialLeviCivita f.X i a b z * unitWeight f b j z -
        spatialLeviCivita f.X j a b z * unitWeight f i b z) := by
  change dx (fun w => volume f w * Cov.y f i j w) a z = _
  rw [product_dx (volume_smooth hf) (Cov.ys hf i j),Cov.upper_compat hf]
  rw [show dx (volume f) a z = _ from volume_connection hf z a]
  simp only [sum_sub_distrib,mul_sub,mul_neg]
  simp only [mul_sum,volume,unitWeight,Cov.y,Cov.chr,mul_assoc,mul_left_comm,mul_comm]
  ring

#print axioms unitWeight_connection

end ADM

end EMKG.Full.Geometry.Charged.Jets
