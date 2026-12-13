import ConstraintBrackets

/-! The coefficient of the bare lapse density in arbitrary spatial
coordinates. No restriction is imposed on the four primary momenta. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def kinN (κ : ℝ) (X P : V) :=
  κ / vol X * ((∑ i, ∑ j, mix X P i j * mix X P j i) - tr X P ^ 2 / 2)

theorem kinetic_factor (κ : ℝ) (X P : V) : kinetic κ X P = N X * kinN κ X P := by
  unfold kinetic kinN
  ring

theorem shape_admK (κ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime) :
    shape (f.X z) (admK κ f z) =
      (κ / vol (f.X z)) • (q (f.X z) * q (f.P z) -
        ((q (f.X z) * q (f.P z)).trace / 2) • (1 : Mat)) := by
  have E := Matrix.mul_nonsing_inv (q (f.X z)) (isUnit_iff_ne_zero.mpr (hf.det z).ne')
  simp only [shape,admK,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_assoc,E,Matrix.mul_one]

private theorem trace_kinetic (B : Mat) (a : ℝ) :
    let U := a • (B - (B.trace / 2) • (1 : Mat))
    (U*U).trace - U.trace^2 = a^2 * ((B*B).trace - B.trace^2 / 2) := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
  ring

theorem kinN_admK (κ : ℝ) (hk : κ ≠ 0) {f : Fields} (hf : RegularFields f) (z : SpaceTime) :
    let U := shape (f.X z) (admK κ f z)
    kinN κ (f.X z) (f.P z) = vol (f.X z) / κ * ((U*U).trace - U.trace^2) := by
  have hv : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  let B := q (f.X z) * q (f.P z)
  have K : kinN κ (f.X z) (f.P z) =
      κ / vol (f.X z) * ((B*B).trace - B.trace^2 / 2) := rfl
  dsimp only
  rw [K,shape_admK κ hf,trace_kinetic]
  unfold B
  field_simp

theorem normal_density (κ e μ : ℝ) (hk : κ ≠ 0) {f : Fields} (hf : RegularFields f)
    (z : SpaceTime) :
    kinN κ (f.X z) (f.P z) - vol (f.X z)*spatialScalar f.X z / κ +
      vol (f.X z)*normalMatterEnergy e μ f z = H κ e μ f z := by
  rw [kinN_admK κ hk hf]
  simp only [H,volume,hamC,scalarConstraint]
  field_simp
  ring

#print axioms kinN_admK
#print axioms normal_density
end EMKG.Full.Geometry.Charged.Jets.ADM
