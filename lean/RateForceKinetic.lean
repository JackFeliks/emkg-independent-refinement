import RateStressBase

/-! Initial kinetic energy and its metric variation at fixed momentum.
The first derivative includes all six metric directions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

theorem flat_kinetic (d : MagneticData) (z : SpaceTime) :
    kinetic 1 ((d.fields 1 2 1).X z) ((d.fields 1 2 1).P z) = -d.energy 2 1 (z.2 0) := by
  let f := d.fields 1 2 1
  have P : q (f.P z) = admPi 1 (f.X z) (d.secondForm 1 2 1 z) :=
    initialMomentum_geometric 1 _ _ (d.symmetric 1 2 1 z)
  have S : spatialScalar f.X z = 0 := by
    have G : spatialLeviCivita f.X = 0 := by
      funext a i j p
      simp [spatialLeviCivita,f,MagneticData.fields,SpatialData.fields,spatialD]
    simp [spatialScalar,spatialRicci,G,ricciProduct,spatialD,Pi.zero_def]
  have C := d.scalar_constraint 1 2 1 z
  rw [scalarConstraint,d.matter_energy,S] at C
  rw [kinetic_admPi 1 _ _ _ one_ne_zero ((d.regular 1 2 1).det z) P,
    (magnetic_slice_flat d 1 2 1).lapse,d.volume_value]
  linear_combination -C

theorem flat_form (d : MagneticData) (z : SpaceTime) :
    let P := q ((d.fields 1 2 1).P z)
    P - (P.trace/2) • (1:Mat) = d.secondForm 1 2 1 z := by
  have K := admK_of_initial 1 (d.fields 1 2 1) z (d.secondForm 1 2 1 z)
    one_ne_zero ((d.regular 1 2 1).det z) (d.symmetric 1 2 1 z) rfl
  simpa only [admK,d.volume_value,d.metric_value,div_one,one_smul,Matrix.one_mul,Matrix.mul_one] using K

private theorem metric_line (X W : V) (r : ℝ) : q (X+r • W) = q X + r • q W := by
  ext i j
  simp [q,add_div,mul_div_assoc]

private theorem raw_delta (A B : Mat) :
    HasDerivAt (fun r : ℝ =>
      let M := (1 + r • B) * A
      (M*M).trace - M.trace^2/2)
      (((A * ((2:ℝ) • (A - (A.trace/2) • (1:Mat)))) * B).trace) 0 := by
  let S := B*A
  have E (r : ℝ) : let M := (1 + r • B) * A
      (M*M).trace - M.trace^2/2 =
        ((A*A).trace + r*(2*(A*S).trace) + r^2*(S*S).trace) - (A.trace+r*S.trace)^2/2 := by
    simp only [S,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    rw [Matrix.trace_mul_comm (B*A) A]
    ring
  simp_rw [E]
  have dr := hasDerivAt_id' (0:ℝ)
  have h := (((dr.mul_const (2*(A*S).trace)).const_add (A*A).trace).fun_add
    ((dr.pow 2).mul_const (S*S).trace)).fun_sub
      ((((dr.mul_const S.trace).const_add A.trace).pow 2).div_const 2)
  apply h.congr_deriv
  simp only [S,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.mul_one,smul_eq_mul]
  rw [← Matrix.mul_assoc A B A,Matrix.trace_mul_comm (A*B) A,← Matrix.mul_assoc A A B,
    Matrix.trace_mul_comm B A]
  norm_num
  ring

theorem kinN_delta {X : V} (hx : q X = 1) (P W : V) :
    HasDerivAt (fun r : ℝ => kinN 1 (X+r • W) P)
      (((q P * ((2:ℝ) • (q P - ((q P).trace/2) • (1:Mat)))) * q W).trace -
        kinN 1 X P * (q W).trace / 2) 0 := by
  have V₀ : vol X = 1 := by simp [vol,hx]
  have V := flat_volume_line hx W
  have A := (V.inv (by simp [V₀])).fun_mul (raw_delta (q P) (q W))
  have E (r : ℝ) : kinN 1 (X+r • W) P =
      let M := (1 + r • q W) * q P
      (vol (X+r • W))⁻¹ * ((M*M).trace - M.trace^2/2) := by
    unfold kinN
    rw [one_div]
    change _ * (((q (X+r • W) * q P)*(q (X+r • W)*q P)).trace -
      (q (X+r • W)*q P).trace^2 / 2) = _
    rw [metric_line,hx]
  simp_rw [E]
  apply A.congr_deriv
  have K : kinN 1 X P = (q P*q P).trace - (q P).trace^2/2 := by
    change 1 / vol X * (((q X * q P)*(q X*q P)).trace - (q X*q P).trace^2/2) = _
    rw [hx,V₀,Matrix.one_mul,div_one,one_mul]
  simp only [K,Pi.inv_apply,zero_smul,add_zero,Matrix.one_mul,V₀]
  ring

#print axioms flat_kinetic
#print axioms kinN_delta
end EMKG.Full.Geometry.Charged.Jets.ADM
