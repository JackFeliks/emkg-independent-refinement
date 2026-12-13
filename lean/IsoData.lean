import ConstrainedLimit

/-! Isotropic canonical components in the ten-coordinate convention of
the finite Hamiltonian. Spatial scale is measured in harmonic time. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical
open scoped Real ContDiff

def isoVec (s l : ℝ) : V := WithLp.toLp 2 ![s,s,s,0,0,0,l,0,0,0]
def isoPoint (s N b c ρ : ℝ) : CanonicalPoint :=
  ((isoVec s N,isoVec b 0), (0,(c,0)),(0,(ρ,0)))
def scale (a H t : ℝ) : ℝ := a * Real.exp (H*t)

theorem q_isoVec (s l : ℝ) : q (isoVec s l) = Matrix.diagonal (fun _ => s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [q, index, isoVec, Matrix.diagonal] <;> rfl

@[simp] theorem N_isoVec (s l : ℝ) : N (isoVec s l) = l := rfl
@[simp] theorem shift_isoVec (s l : ℝ) : shift (isoVec s l) = 0 := by
  funext i; fin_cases i <;> rfl
@[simp] theorem det_isoVec (s l : ℝ) : (q (isoVec s l)).det = s^3 := by
  rw [q_isoVec,Matrix.det_diagonal]; simp
theorem scale_pos {a : ℝ} (ha : 0 < a) (H t : ℝ) : 0 < scale a H t := mul_pos ha (Real.exp_pos _)
@[simp] theorem scale_zero (a H : ℝ) : scale a H 0 = a := by simp [scale]
theorem scale_smooth (a H : ℝ) : ContDiff ℝ ∞ (scale a H) := by unfold scale; fun_prop
theorem scale_deriv (a H t : ℝ) : HasDerivAt (scale a H) (H*scale a H t) t := by
  have E := (((hasDerivAt_id' t).const_mul H).exp).const_mul a
  exact E.congr_deriv (by unfold scale; ring)

end EMKG.Full.Geometry
