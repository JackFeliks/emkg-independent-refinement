import GaugeCovBlock

/-! Antisymmetrisation removes the inhomogeneous connection terms before
contraction. The result is the full Ricci tensor variation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Cov
open Set Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

def riem (f : Fields) (k a i j : Axis) : Scalar := fun z =>
  block f k a i j z - block f k j i a z

theorem riem_s (hf : RegularFields f) (k a i j : Axis) : ContDiff ℝ ∞ (riem f k a i j) :=
  (block_s hf k a i j).sub (block_s hf k j i a)

theorem riem_rate (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (h : vel f m s t)
    (k a i j : Axis) (x : Spatial) :
    let z := (t,x)
    md m s (riem f k a i j) z =
      dx s a z * riem f k m i j z + dx s i z * riem f k a m j z +
      dx s j z * riem f k a i m z - δ k m * ∑ l, dx s l z * riem f l a i j z := by
  dsimp only
  unfold riem
  rw [msub (block_s hf k a i j) (block_s hf k j i a),
    block_rate hf hs h,block_rate hf hs h,comm (smooth_dx hs i) j a,comm hs j a,
    csym f k a m,csym f k j m]
  simp only [mul_sub,sum_sub_distrib]
  ring

abbrev ric (f : Fields) := spatialRicci (chr f)

theorem contraction (f : Fields) (i j : Axis) :
    ric f i j = fun z => ∑ k, riem f k k i j z := by
  funext z
  apply sum_congr rfl
  intro k _
  simp only [riem,block,link,ricciProduct,sum_sub_distrib,dx]
  ring

theorem ric_s (hf : RegularFields f) (i j : Axis) : ContDiff ℝ ∞ (ric f i j) := by
  rw [contraction]
  exact ContDiff.sum (s:=univ) fun k _ => riem_s hf k k i j

theorem ricci (hf : RegularFields f) (hs : ContDiff ℝ ∞ s) (h : vel f m s t)
    (i j : Axis) (x : Spatial) :
    md m s (ric f i j) (t,x) = dx s i (t,x)*ric f m j (t,x) +
      dx s j (t,x)*ric f i m (t,x) := by
  rw [contraction,contraction,contraction,
    msum (fun k => riem f k k i j) (fun k => riem_s hf k k i j)]
  simp only [riem_rate hf hs h,sum_sub_distrib,sum_add_distrib,δ,ite_mul,
    zero_mul,one_mul,sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [mul_sum]
  ring

#print axioms riem_rate
#print axioms ricci
end EMKG.Full.Geometry.Charged.Jets.ADM.Cov
