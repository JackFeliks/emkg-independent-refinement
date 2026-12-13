import DiagCore

noncomputable section
namespace EMKG.Branch

def isoH (x b : ℝ) : Triple := fun _ => b/(2*x)
def isoR (x d b : ℝ) : ℝ := (d-3*b/2)/x
def isoPhi (x : ℝ) : ℝ := 2/(1+x^2/4)
def isoW (x : ℝ) : ℝ := -x*isoPhi x/4

set_option maxHeartbeats 1500000 in
theorem primary_reduction (x d b : ℝ) (hx : 0 < x) :
    F x d b = 2*x*(isoR x d b/3 +
      x*scaleD (isoH x b) (isoR x d b) (isoPhi x) (isoW x)) := by
  dsimp [F, scaleD, gravD, thetaD, isoH, isoR, isoW, isoPhi]
  have hS : 0 < 1+x^2/4 := by positivity
  field_simp
  ring

set_option maxHeartbeats 2000000 in
theorem momentum_reduction (x d b : ℝ) (hx : 0 < x) (i : Fin 3) :
    G x d b = -3*x*(momD (isoH x b) (isoR x d b) i * (1+2*x*isoH x b i) +
      Real.sqrt (1-b)/3 - x*lagD (isoH x b) (isoR x d b) (isoPhi x) (isoW x)/2)
      + F x d b/4 := by
  dsimp [F, G, momD, lagD, gravD, thetaD, isoH, isoR, isoW, isoPhi]
  have hS : 0 < 1+x^2/4 := by positivity
  field_simp
  ring

theorem volume_reduction (q : Triple) (b : ℝ) (hq : ∀ i, 1/2 < q i)
    (hs : ∀ i j, q i = q j) (hb : b = 1 - 1/q 0) (i : Fin 3) :
    q i / (3*diagV q) = Real.sqrt (1-b)/3 := by
  have hp : 0 < q 0 := by linarith [hq 0]
  have hv : diagV q = q 0 * Real.sqrt (q 0) := by
    unfold diagV
    rw [hs 1 0, hs 2 0, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
  rw [hv, hs i 0, hb, sub_sub_cancel, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  field_simp

end EMKG.Branch
