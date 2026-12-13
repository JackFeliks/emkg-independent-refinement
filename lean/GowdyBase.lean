import EvolvingChart
import LongitudinalAlgebra
import ChargedStress

/-! Plane-symmetric massless real scalar data in harmonic time. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Set
open scoped Matrix ContDiff Real
abbrev S := SpaceTime → ℝ
def dt (f : S) (z : SpaceTime) := fderiv ℝ f z timeAxis
def dx (f : S) (z : SpaceTime) := spatialD f z 0
def rad (z : SpaceTime) := Real.exp z.1

structure Profile (κ : ℝ) where
  u : S
  φ : S
  smoothU : ContDiff ℝ ∞ u
  smoothPhi : ContDiff ℝ ∞ φ
  periodicU : FieldPeriodic u
  periodicPhi : FieldPeriodic φ
  inactiveU : ∀ z (i : Axis), i ≠ 0 → spatialD u z i = 0
  inactivePhi : ∀ z (i : Axis), i ≠ 0 → spatialD φ z i = 0
  timeU : ∀ z, dt u z = -1/4 + κ/4*((dt φ z)^2+(rad z)^2*(dx φ z)^2)
  spaceU : ∀ z, dx u z = κ/2*dt φ z*dx φ z
  wave : ∀ z, dt (dt φ) z = (rad z)^2*dx (dx φ) z

def diag3 (a b c : ℝ) : Mat := Matrix.diagonal ![a,b,c]
def config (m R : ℝ) : V := packInitial (diag3 (m^2) R R,m*R,0)
def mom (κ m R v : ℝ) : V := packInitial
  (diag3 (-1/(κ*m^2)) (-(v+1/2)/(κ*R)) (-(v+1/2)/(κ*R)),0,0)
def jetX (m R k : ℝ) (i : Axis) : V := if i=0 then
  packInitial (diag3 (2*m^2*k) 0 0,m*R*k,0) else 0
namespace Profile
variable {κ : ℝ} (d : Profile κ)
def m (z : SpaceTime) := Real.exp (d.u z)
def fields : Fields where
  X z := config (d.m z) (rad z)
  P z := mom κ (d.m z) (rad z) (dt d.u z)
  φ z := (d.φ z,0)
  p z := (dt d.φ z,0)
  A := 0
  E := 0
end Profile
@[simp] theorem q_config (m R : ℝ) : q (config m R) = diag3 (m^2) R R :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _
@[simp] theorem N_config (m R : ℝ) : N (config m R) = m*R := rfl
@[simp] theorem shift_config (m R : ℝ) : shift (config m R) = 0 := shift_packInitial _ _ _
@[simp] theorem q_mom (κ m R v : ℝ) : q (mom κ m R v) =
    diag3 (-1/(κ*m^2)) (-(v+1/2)/(κ*R)) (-(v+1/2)/(κ*R)) :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _
theorem det_config (m R : ℝ) : (q (config m R)).det = (m*R)^2 := by
  simp [diag3,Matrix.det_diagonal,Fin.prod_univ_three]; ring
theorem vol_config (m R : ℝ) (hm : 0 < m) (hr : 0 < R) : vol (config m R) = m*R := by
  rw [vol,det_config,Real.sqrt_sq (mul_pos hm hr).le]
theorem metric_positive (m R : ℝ) (hm : 0 < m) (hr : 0 < R) : (q (config m R)).PosDef := by
  rw [q_config]
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> simp [hr,sq_pos_of_pos hm]
theorem inverse_config (m R : ℝ) (hm : m≠0) (hr : R≠0) :
    (q (config m R))⁻¹ = diag3 ((m^2)⁻¹) R⁻¹ R⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [q_config,diag3,diag3,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hm,hr]
end EMKG.Full.Geometry.Gowdy
