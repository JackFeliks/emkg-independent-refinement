import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Scalar elimination in the isotropic proof. Here T = z²/t and U is
the part of V independent of b, so V = U - (3d/4)b. All coefficients
are real specializations after the nonzero denominators have been checked.
-/
noncomputable section
namespace Midpoint

def A (d T b : ℝ) : ℝ := b^2/4 + (2*d+1)*b - (d^2+2*d/3+T)
def V (d U b : ℝ) : ℝ := U - 3*d*b/4
def H (d U z : ℝ) : ℝ := z^2 - 3*d*U/2 - 9*d^2*(2*d+1)/4
def I (d T U z : ℝ) : ℝ := U^2-z^2 + 9*d^2*(d^2+2*d/3+T)/4
def elim (d T U z : ℝ) : ℝ :=
  (I d T U z)^2/4 - (2*d+1)*I d T U z*H d U z - (d^2+2*d/3+T)*(H d U z)^2

theorem remainder (d T U z b : ℝ) :
    (V d U b)^2 - z^2*(1-b) =
      (9*d^2/4)*A d T b + H d U z*b + I d T U z := by
  unfold A V H I
  ring

private theorem scaleA {d T U z : ℝ} (hn : H d U z ≠ 0) :
    (H d U z)^2*A d T (-(I d T U z)/H d U z) = elim d T U z := by
  unfold A elim
  field_simp
  ring

/-- An admissible specialization of the reduced equations is equivalent
to a zero of the eliminant with the reconstructed b and the strict sign.
The common-root exclusion for H and I is a separate finite calculation. -/
theorem reconstruction {d T U z b : ℝ} (hz : 0 < z) (hb : b < 1)
    (noCommon : H d U z = 0 → I d T U z ≠ 0) :
    (A d T b = 0 ∧ V d U b = z * Real.sqrt (1-b)) ↔
    (elim d T U z = 0 ∧ H d U z ≠ 0 ∧ b = -(I d T U z)/H d U z ∧ 0 < V d U b) := by
  have he := remainder d T U z b
  have hpos := sub_pos.mpr hb
  have hp := mul_pos hz (Real.sqrt_pos.mpr hpos)
  have hs : (z * Real.sqrt (1-b))^2 = z^2*(1-b) := by
    rw [mul_pow,Real.sq_sqrt hpos.le]
  constructor
  · rintro ⟨a,v⟩
    rw [a,v,hs] at he
    have hr : H d U z*b + I d T U z = 0 := by linarith only [he]
    have hn : H d U z ≠ 0 := by
      intro hh
      rw [hh,zero_mul,zero_add] at hr
      exact noCommon hh hr
    have hrec : b = -(I d T U z)/H d U z :=
      (eq_div_iff hn).mpr (by linarith only [hr])
    refine ⟨?_,hn,hrec,v.symm ▸ hp⟩
    rw [← scaleA hn, ← hrec, a, mul_zero]
  · rintro ⟨e,hn,recb,hv⟩
    have a : A d T b = 0 := by
      rw [recb]
      exact (mul_eq_zero.mp ((scaleA hn).trans e)).resolve_left (pow_ne_zero _ hn)
    have hrec := (eq_div_iff hn).mp recb
    rw [a] at he
    have sq : (V d U b)^2 = (z * Real.sqrt (1-b))^2 := by
      rw [hs]
      linarith only [he,hrec]
    exact ⟨a, (sq_eq_sq₀ hv.le hp.le).mp sq⟩

#print axioms remainder
#print axioms reconstruction
end Midpoint
