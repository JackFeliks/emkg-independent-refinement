import GaugeCovCalc

/-! Contravariant metric and first-kind connection under the prescribed
Lie variation. No assumption of initial flatness enters these identities. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

theorem yg (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    ∑ a, y f i a z * g f a j z = δ i j :=
  congrFun (congrFun (Matrix.nonsing_inv_mul (q (f.X z))
    (isUnit_iff_ne_zero.mpr (hf.det z).ne')) i) j

theorem gy (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    ∑ a, g f i a z * y f a j z = δ i j :=
  congrFun (congrFun (Matrix.mul_nonsing_inv (q (f.X z))
    (isUnit_iff_ne_zero.mpr (hf.det z).ne')) i) j

theorem contract (hf : RegularFields f) (z : SpaceTime) (v w : Axis → ℝ)
    (h : ∀ i, ∑ a, v a * g f a i z = w i) (j : Axis) :
    v j = ∑ i, w i * y f i j z := by
  simp only [← h,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,gy hf]
  simp [δ]

theorem inverse (hf : RegularFields f) (h : vel f m s t) (k l : Axis) (x : Spatial) :
    md m s (y f k l) (t,x) = -(δ m l * ∑ a, y f k a (t,x)*dx s a (t,x)) -
      δ k m * ∑ a, dx s a (t,x)*y f a l (t,x) := by
  let z : SpaceTime := (t,x)
  let v := fun a => md m s (y f k a) z
  let A := ∑ a, y f k a z * dx s a z
  let w := fun i => -(A*g f m i z) - δ k m*dx s i z
  have E (i : Axis) : ∑ a, v a * g f a i z = w i := by
    have H := msum (fun a b => y f k a b*g f a i b)
      (fun a => (ys hf k a).mul (gs hf a i)) m s (t,x)
    have V : (fun b => ∑ a, y f k a b*g f a i b) = fun _ => δ k i :=
      funext fun _ => yg hf _ _ _
    rw [V,show md m s (fun _ => δ k i) (t,x)=0 by simp [md,dt,dx,spatialD]] at H
    simp only [fun a => mmul (ys hf k a) (gs hf a i),metric hf h,mul_add,sum_add_distrib] at H
    have W : (∑ a, y f k a z * (dx s a z*g f m i z)) = A*g f m i z := by
      simp only [A,sum_mul,mul_assoc]
    have Q : (∑ a, y f k a z * (dx s i z*g f a m z)) = δ k m*dx s i z := by
      rw [← yg hf z,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    dsimp only [v,w]
    unfold z at W Q ⊢
    rw [W,Q] at H
    linarith only [H]
  have H := contract hf z v w E l
  have W : (∑ i, A*g f m i z*y f i l z) = A*δ m l := by
    simp only [← gy hf z m l,mul_sum,mul_assoc]
  simp only [w,sub_mul,neg_mul,sum_sub_distrib,sum_neg_distrib,W] at H
  rw [show (∑ i, δ k m * dx s i z * y f i l z) =
    δ k m * ∑ i, dx s i z * y f i l z by simp only [mul_sum,mul_assoc]] at H
  rw [mul_comm A] at H
  exact H

def low (f : Fields) (l i j : Axis) : Scalar := fun z =>
  dx (g f j l) i z + dx (g f i l) j z - dx (g f i j) l z

theorem ls (hf : RegularFields f) (l i j : Axis) : ContDiff ℝ ∞ (low f l i j) :=
  ((smooth_dx (gs hf j l) i).add (smooth_dx (gs hf i l) j)).sub (smooth_dx (gs hf i j) l)

theorem low_rate (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (h : vel f m s t)
    (l i j : Axis) (x : Spatial) :
    md m s (low f l i j) (t,x) =
      dx s l (t,x)*low f m i j (t,x) + dx s i (t,x)*low f l m j (t,x) +
      dx s j (t,x)*low f l i m (t,x) + 2*dx (dx s i) j (t,x)*g f m l (t,x) := by
  have A (a b c : Axis) := mddx hs (gs hf a b)
    (((smooth_dx hs a).mul (gs hf m b)).add ((smooth_dx hs b).mul (gs hf a m)))
    (metric hf h a b) c x
  have D (a b c : Axis) := smooth_dx (gs hf a b) c
  unfold low
  rw [msub ((D j l i).add (D i l j)) (D i j l),madd (D j l i) (D i l j)]
  simp only [A,fun a b c d => sum_dx ((smooth_dx hs a).mul (gs hf m b))
    ((smooth_dx hs c).mul (gs hf d m)),fun a b c => product_dx (smooth_dx hs a) (gs hf b c)]
  rw [comm hs j i,comm hs l i,comm hs l j,gsym f m j]
  ring

#print axioms inverse
#print axioms low_rate
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
