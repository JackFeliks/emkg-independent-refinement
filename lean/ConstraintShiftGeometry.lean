import ConstraintShiftGeometryVolume

/-! The canonical transport divergence is the geometric momentum constraint
after multiplying by the spatial volume. The metric need not be diagonal. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

def piMixed (f : Fields) (z : SpaceTime) : Mat := q (f.P z) * q (f.X z)

def adjustedK (κ : ℝ) (f : Fields) (z : SpaceTime) : Mat :=
  let B := (q (f.X z))⁻¹ * admK κ f z
  B - B.trace • (1 : Mat)

theorem adjustedK_eq (κ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime) :
    adjustedK κ f z = (κ / volume f z) • piMixed f z := by
  let c := κ/volume f z
  let M := piMixed f z
  have B : (q (f.X z))⁻¹ * admK κ f z = c • (M - (M.trace/2) • (1 : Mat)) := by
    have hi := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hf.det z).ne')
    rw [admK]
    simp only [c,volume,M,piMixed,Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc,
      hi,Matrix.one_mul,Matrix.trace_mul_comm (q (f.X z)) (q (f.P z))]
  change adjustedK κ f z = c • M
  simp only [adjustedK,B,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,
    Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem piMixed_smooth {f : Fields} (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => piMixed f z i j) := by
  simp only [piMixed,Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    (cd_q hf.P.contDiffAt i k).mul (cd_q hf.X.contDiffAt k j)

theorem adjustedK_smooth (κ : ℝ) {f : Fields} (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (fun z => adjustedK κ f z i j) := by
  simp only [adjustedK_eq κ hf,Matrix.smul_apply,smul_eq_mul]
  exact (contDiff_const.div (volume_smooth hf) (fun z => (Real.sqrt_pos.mpr (hf.det z)).ne')).mul
    (piMixed_smooth hf i j)

theorem adjustedK_weight (κ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime)
    (i j : Axis) : volume f z * adjustedK κ f z i j = κ * piMixed f z i j := by
  have hv : volume f z ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
  simp only [adjustedK_eq κ hf,Matrix.smul_apply,smul_eq_mul]
  field_simp

private theorem adjustedK_product (κ : ℝ) {f : Fields} (hf : RegularFields f) (z : SpaceTime)
    (i j : Axis) :
    volume f z * spatialD (fun y => adjustedK κ f y i j) z i +
      (∑ b, spatialLeviCivita f.X b b i z * (volume f z * adjustedK κ f z i j)) =
        κ * spatialD (fun y => piMixed f y i j) z i := by
  have H := spatialD_mul (volume_smooth hf) (adjustedK_smooth κ hf i j) z i
  simp only [adjustedK_weight κ hf,volume_connection hf] at H
  rw [spatialD_mul contDiff_const (piMixed_smooth hf i j),
    show spatialD (fun _ => κ) z i = 0 by simp [spatialD],zero_mul,zero_add] at H
  rw [H,← Finset.sum_mul]
  ring

theorem vacuum_momentum_divergence (κ : ℝ) {f : Fields} (hf : RegularFields f)
    (j : Axis) (z : SpaceTime) :
    2 * vol (f.X z) * GaugeExample.vacuumMomentum f.X (admK κ f) j z =
      κ * (2*(∑ a, spatialD (fun y => (q (f.P y)*q (f.X y)) a j) z a) -
        ∑ a, ∑ b, q (f.P z) a b * q (spatialD f.X z j) a b) := by
  let L := adjustedK κ f
  let Γ := spatialLeviCivita f.X
  let v := volume f z
  have D : v * GaugeExample.vacuumMomentum f.X (admK κ f) j z =
      κ * (∑ a, spatialD (fun y => piMixed f y a j) z a) -
      κ * (∑ a, ∑ b, Γ b a j z * piMixed f z a b) := by
    change v * (∑ a, (spatialD (fun y => L y a j) z a +
      ∑ b, (Γ a a b z * L z b j - Γ b a j z * L z a b))) = _
    have E (a b : Axis) : v * (Γ a a b z * L z b j - Γ b a j z * L z a b) =
        Γ a a b z * (v * L z b j) - κ * (Γ b a j z * piMixed f z a b) := by
      rw [mul_sub,mul_left_comm v (Γ a a b z),mul_left_comm v (Γ b a j z),
        show v * L z a b = _ from adjustedK_weight κ hf z a b]
      ring
    simp only [Finset.mul_sum,mul_add,E]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [← add_sub_assoc,Finset.sum_comm (f:=fun a b => Γ a a b z * (v * L z b j)),
      ← Finset.sum_add_distrib]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => adjustedK_product κ hf z i j)
  have C := christoffel_contraction (f.X z) (spatialD f.X z) (hf.det z)
    (q (f.P z)) (q_symmetric _) j
  have H : 2 * (∑ a, ∑ b, Γ b a j z * piMixed f z a b) =
      ∑ a, ∑ b, q (f.P z) a b * q (spatialD f.X z j) a b := by
    simpa only [Γ,piMixed,spatialLeviCivita_eq_gamma _ hf.X] using C
  rw [mul_assoc,show vol (f.X z) = v from rfl,D,← H]
  unfold piMixed
  ring

#print axioms vacuum_momentum_divergence
end EMKG.Full.Geometry.Charged.Jets.ADM
