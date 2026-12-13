import GaugeCovInverse

/-! Raise the first-kind connection. The inhomogeneous term in the
connection variation is the Hessian of s. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

theorem mhalf {u : Scalar} (hu : ContDiff ℝ ∞ u) (m : Axis) (s : Scalar) (z : SpaceTime) :
    md m s (fun r => u r / 2) z = md m s u z / 2 := by
  have E (a : SpaceTime) :
      fderiv ℝ (fun r => u r / 2) z a = fderiv ℝ u z a / 2 :=
    (Gowdy.line_derivative (hu.div_const 2) z a).unique
      ((Gowdy.line_derivative hu z a).div_const 2)
  unfold md dt dx spatialD
  rw [E,E]
  ring

private theorem raising (m k : Axis) (Y : Axis → Axis → ℝ)
    (L M N G p : Axis → ℝ) (u v w : ℝ) (h : ∑ l, Y k l*G l = δ k m) :
    (∑ l, ((-(δ m l * ∑ a, Y k a*p a) - δ k m * ∑ a, p a*Y a l)*L l +
        Y k l*(p l*L m + u*M l + v*N l + 2*w*G l))) / 2 =
      u*((∑ l, Y k l*M l)/2) + v*((∑ l, Y k l*N l)/2) +
      δ k m*(w - ∑ a, p a*((∑ l, Y a l*L l)/2)) := by
  let A := ∑ a, Y k a*p a
  have E : (∑ l, δ m l*A*L l) = A*L m := by simp [δ]
  have F : (∑ l, (δ k m * ∑ a, p a*Y a l)*L l) =
      δ k m * (∑ a, p a*(∑ l, Y a l*L l)) := by
    simp only [mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  have B : (∑ l, Y k l*(p l*L m + u*M l + v*N l + 2*w*G l)) =
      A*L m + u*(∑ l, Y k l*M l) + v*(∑ l, Y k l*N l) + 2*w*δ k m := by
    rw [← h]
    simp only [A,sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    ring
  have T : (∑ a, p a*((∑ l, Y a l*L l)/2)) = (∑ a, p a*(∑ l, Y a l*L l))/2 := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_add_distrib,B]
  simp only [sub_mul,neg_mul,sum_sub_distrib,sum_neg_distrib,F,T]
  rw [E]
  ring

def hess (f : Fields) (s : Scalar) (i j : Axis) : Scalar := fun z =>
  dx (dx s i) j z - ∑ a, dx s a z * chr f a i j z

theorem hsmooth (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (i j : Axis) :
    ContDiff ℝ ∞ (hess f s i j) :=
  (smooth_dx (smooth_dx hs i) j).sub
    (ContDiff.sum (s:=univ) fun a _ => (smooth_dx hs a).mul (cs hf a i j))

theorem connection (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (h : vel f m s t)
    (k i j : Axis) (x : Spatial) :
    md m s (chr f k i j) (t,x) = dx s i (t,x) * chr f k m j (t,x) +
      dx s j (t,x) * chr f k i m (t,x) + δ k m * hess f s i j (t,x) := by
  let z : SpaceTime := (t,x)
  have D (l : Axis) := (ys hf k l).mul (ls hf l i j)
  have A : chr f k i j = fun r => (∑ l, y f k l r*low f l i j r)/2 := rfl
  rw [A,mhalf (ContDiff.sum (s:=univ) fun l _ => D l),
    msum (fun l r => y f k l r*low f l i j r) D]
  simp only [fun l => mmul (ys hf k l) (ls hf l i j),inverse hf h,low_rate hf hs h]
  apply raising m k (fun a l => y f a l z) (fun l => low f l i j z)
    (fun l => low f l m j z) (fun l => low f l i m z) (fun l => g f m l z)
    (fun a => dx s a z) (dx s i z) (dx s j z) (dx (dx s i) j z)
  rw [← yg hf z k m]
  exact sum_congr rfl fun l _ => by rw [gsym f m l]

#print axioms connection
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
