import MetricCurvature
import KineticBridge

/-! Initial ADM Legendre map for arbitrary symmetric second fundamental
form in non-diagonal spatial coordinates. Both signs use k = q̇/(2N)
in zero shift. Pointwise statements apply to spatially varying data. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical Matrix
open scoped Matrix
set_option maxHeartbeats 1200000

def shape (X : V) (k : Mat) : Mat := k * (q X)⁻¹

def admPi (κ : ℝ) (X : V) (k : Mat) : Mat :=
  (vol X / κ) • ((q X)⁻¹ * k * (q X)⁻¹ - (shape X k).trace • (q X)⁻¹)

theorem admPi_symm (κ : ℝ) (X : V) {k : Mat} (hk : k.transpose = k) :
    (admPi κ X k).transpose = admPi κ X k := by
  have sym : ((q X)⁻¹).transpose = (q X)⁻¹ := by rw [Matrix.transpose_nonsing_inv, q_symmetric]
  simp only [admPi,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,sym,hk,Matrix.mul_assoc]

theorem admPi_mixed (κ : ℝ) (X : V) (k : Mat) (hd : 0 < (q X).det) :
    q X * admPi κ X k = (vol X / κ) • (shape X k - (shape X k).trace • (1 : Mat)) := by
  have hi := Matrix.mul_nonsing_inv (q X) (isUnit_iff_ne_zero.mpr hd.ne')
  simp only [admPi,Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc,hi,Matrix.one_mul,shape]

private theorem trace_tracefree (B : Mat) :
    (B - B.trace • (1 : Mat)).trace = -2 * B.trace := by
  simp [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one]
  ring

private theorem square_tracefree (B : Mat) :
    ((B - B.trace • (1 : Mat)) * (B - B.trace • (1 : Mat))).trace -
      (B - B.trace • (1 : Mat)).trace^2 / 2 = (B*B).trace - B.trace^2 := by
  rw [trace_tracefree]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat,smul_eq_mul]
  ring

/-- Recover k from the canonical momentum and the same metric. -/
theorem inverse_admPi (κ : ℝ) (X : V) (k : Mat) (hκ : κ ≠ 0) (hd : 0 < (q X).det) :
    (κ / vol X) • (q X * admPi κ X k * q X -
      ((q X * admPi κ X k).trace / 2) • q X) = k := by
  have hv : vol X ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hi := Matrix.nonsing_inv_mul (q X) (isUnit_iff_ne_zero.mpr hd.ne')
  rw [admPi_mixed κ X k hd, Matrix.trace_smul,trace_tracefree]
  simp only [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,shape,Matrix.mul_assoc,hi,Matrix.mul_one,
    smul_eq_mul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  field_simp
  ring

/-- The kinetic term in the existing Hamiltonian in terms of its
geometric initial curvature. -/
theorem kinetic_admPi (κ : ℝ) (X P : V) (k : Mat) (hκ : κ ≠ 0)
    (hd : 0 < (q X).det) (hP : q P = admPi κ X k) :
    kinetic κ X P = N X * vol X / κ *
      ((shape X k * shape X k).trace - (shape X k).trace^2) := by
  have hv : vol X ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  change N X * κ / vol X * (((q X * q P) * (q X * q P)).trace -
    (q X * q P).trace^2 / 2) = _
  rw [hP,admPi_mixed κ X k hd]
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [smul_eq_mul]
  have H := square_tracefree (shape X k)
  field_simp
  linear_combination 2 * N X * H

end EMKG.Full.Geometry
