import GaugeCovConnection

/-! Natural variation of the unsymmetrised block ∂Γ+ΓΓ. All troublesome
Hessian and third-derivative terms are symmetric in the last curvature
indices and will cancel upon antisymmetrisation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

def link (f : Fields) (k a i j : Axis) : Scalar := fun z =>
  ∑ l, chr f k a l z * chr f l i j z

def block (f : Fields) (k a i j : Axis) : Scalar := fun z =>
  dx (chr f k i j) a z + link f k a i j z

theorem link_s (hf : RegularFields f) (k a i j : Axis) : ContDiff ℝ ∞ (link f k a i j) :=
  ContDiff.sum (s:=univ) fun l _ => (cs hf k a l).mul (cs hf l i j)

theorem block_s (hf : RegularFields f) (k a i j : Axis) : ContDiff ℝ ∞ (block f k a i j) :=
  (smooth_dx (cs hf k i j) a).add (link_s hf k a i j)

theorem link_rate (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (h : vel f m s t)
    (k a i j : Axis) (x : Spatial) :
    let z := (t,x)
    md m s (link f k a i j) z =
      dx s a z * link f k m i j z + dx s i z * link f k a m j z +
      dx s j z * link f k a i m z + dx (dx s i) j z * chr f k a m z +
      δ k m * ∑ l, hess f s a l z * chr f l i j z := by
  intro z
  have E : (∑ l, chr f k a l z * δ l m) = chr f k a m z := by simp [δ]
  have Q : dx (dx s i) j z * chr f k a m z =
      ∑ l, ((dx s l z*chr f k a m z)*chr f l i j z +
       chr f k a l z*(δ l m*hess f s i j z)) := by
    have B : (∑ l, chr f k a l z*(δ l m*hess f s i j z)) =
        chr f k a m z*hess f s i j z := by
      rw [← E,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [sum_add_distrib,B]
    have T : (∑ l, (dx s l z*chr f k a m z)*chr f l i j z) =
        chr f k a m z*(∑ l, dx s l z*chr f l i j z) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [T,hess]
    ring
  unfold link
  rw [msum (fun l p => chr f k a l p * chr f l i j p)
    (fun l => (cs hf k a l).mul (cs hf l i j)),Q]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  dsimp only [z]
  rw [mmul (cs hf k a l) (cs hf l i j),connection hf hs h,connection hf hs h]
  ring

theorem hess_rate (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (a i j : Axis) (z : SpaceTime) :
    dx (hess f s i j) a z + (∑ l, hess f s a l z*chr f l i j z) =
      dx (dx (dx s i) j) a z - ∑ l, dx s l z * block f l a i j z := by
  have V (l : Axis) := (smooth_dx hs l).mul (cs hf l i j)
  unfold hess
  rw [RicciCalc.derivative_sub (smooth_dx (smooth_dx hs i) j)
      (ContDiff.sum (s:=univ) fun l _ => V l),
    xsum (fun l r => dx s l r*chr f l i j r) V]
  have E : (∑ l, (∑ r, dx s r z * chr f r a l z)*chr f l i j z) =
      ∑ r, dx s r z * link f r a i j z := by
    simp only [link,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [fun l => product_dx (smooth_dx hs l) (cs hf l i j),
    block,sub_mul,mul_add,sum_add_distrib,sum_sub_distrib,E]
  have A : (∑ l, dx (dx s a) l z*chr f l i j z) = ∑ l, dx (dx s l) a z*chr f l i j z :=
    sum_congr rfl fun l _ => by rw [comm hs a l]
  rw [A]
  ring

theorem block_rate (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (h : vel f m s t)
    (k a i j : Axis) (x : Spatial) :
    let z := (t,x)
    md m s (block f k a i j) z =
      dx s a z * block f k m i j z + dx s i z * block f k a m j z +
      dx s j z * block f k a i m z + dx (dx s i) j z * chr f k a m z +
      dx (dx s i) a z * chr f k m j z + dx (dx s j) a z * chr f k i m z +
      δ k m * (dx (dx (dx s i) j) a z - ∑ l, dx s l z * block f l a i j z) := by
  intro z
  have A := (smooth_dx hs i).mul (cs hf k m j)
  have B := (smooth_dx hs j).mul (cs hf k i m)
  have C := (contDiff_const (c:=δ k m)).mul (hsmooth hf hs i j)
  have R := mddx hs (cs hf k i j) ((A.add B).add C) (connection hf hs h k i j) a x
  rw [sum_dx (A.add B) C,sum_dx A B,product_dx (smooth_dx hs i) (cs hf k m j),
    product_dx (smooth_dx hs j) (cs hf k i m),
    RicciCalc.derivative_scale (hsmooth hf hs i j)] at R
  rw [← hess_rate hf hs a i j z]
  dsimp only [z]
  unfold block
  rw [madd (smooth_dx (cs hf k i j) a) (link_s hf k a i j),R,link_rate hf hs h]
  ring

#print axioms block_rate
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
