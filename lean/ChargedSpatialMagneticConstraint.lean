import ChargedSpatialMagnetic

/-! Magnetic energy and the exact nonzero momentum source. The transverse
source is the derivative of the product of two periodic functions. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.MagneticData
open Physical Gowdy Repair.Midpoint Repair.Midpoint.Gauge Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 2600000
variable (d : MagneticData) (κ e μ : ℝ)

theorem vector_deriv (i j : Axis) (z : SpaceTime) :
    spatialD ((d.fields κ e μ).A i) z j =
      if i=1 ∧ j=0 then deriv d.L (z.2 0) else 0 := by
  by_cases hi : i=1
  · subst i
    by_cases hj : j=0 <;> simpa [fields,hj] using SpatialData.axis_deriv d.smoothL z j
  · simp [fields,hi,spatialD]

theorem metric_value (z : SpaceTime) : q ((d.fields κ e μ).X z) = 1 :=
  d.toSpatialData.metric_value κ e μ z

theorem volume_value (z : SpaceTime) : vol ((d.fields κ e μ).X z) = 1 := by
  change vol (Gowdy.config 1 1)=_
  rw [vol_config _ _ zero_lt_one zero_lt_one,one_mul]

theorem matter_energy (z : SpaceTime) :
    normalMatterEnergy e μ (d.fields κ e μ) z = d.energy e μ (z.2 0) := by
  have D (i : Axis) : spatialD (d.fields κ e μ).φ z i = 0 := by simp [fields,SpatialData.fields,spatialD]
  have iv (i j : Axis) : inv ((d.fields κ e μ).X z) i j = (1:Mat) i j := by
    simp [inv,d.metric_value]
  simp only [normalMatterEnergy,d.metric_value,d.vector_deriv,D,d.volume_value,iv]
  simp (config := {decide := true}) [fields,SpatialData.fields,chargedD,dot,energy,SpatialData.energy,
    Matrix.one_apply,Fin.sum_univ_three]
  ring

theorem matter_momentum (he : e≠0) (j : Axis) (z : SpaceTime) :
    matterMomentum e (d.fields κ e μ) j z =
      if j=1 then -(d.B (z.2 0)*deriv d.L (z.2 0) + deriv d.B (z.2 0)*d.L (z.2 0)) else 0 := by
  have D (i : Axis) : spatialD (d.fields κ e μ).φ z i = 0 := by simp [fields,SpatialData.fields,spatialD]
  simp only [matterMomentum,d.vector_deriv,D,d.volume_value]
  fin_cases j <;> simp (config := {decide := true}) [fields,SpatialData.fields,chargedD,dot]
  field_simp
  ring

private theorem shape_trace (v b : ℝ) :
    (shapeMatrix v b).trace=v-1 ∧
    (shapeMatrix v b * shapeMatrix v b).trace = v^2+2*b^2+1/2 := by
  simp [shapeMatrix,Matrix.trace,Fin.sum_univ_three]
  constructor <;> ring

theorem scalar_constraint (z : SpaceTime) :
    scalarConstraint κ e μ (d.fields κ e μ) (d.secondForm κ e μ z) z = 0 := by
  have S : spatialScalar (d.fields κ e μ).X z = 0 := by
    have G : spatialLeviCivita (d.fields κ e μ).X = 0 := by
      funext a i j p
      simp [spatialLeviCivita,fields,SpatialData.fields,spatialD]
    simp [spatialScalar,spatialRicci,G,ricciProduct,spatialD,Pi.zero_def]
  simp only [scalarConstraint,S,shape,d.metric_value,show (1:Mat)⁻¹ = 1 by simp,Matrix.mul_one,
    d.matter_energy,secondForm,(shape_trace _ _).1,(shape_trace _ _).2,longitudinal]
  ring

private theorem mixed_value (z : SpaceTime) :
    let B := (q ((d.fields κ e μ).X z))⁻¹*d.secondForm κ e μ z
    let l := 1/2-d.longitudinal κ e μ (z.2 0)
    let o := d.offDiag κ (z.2 0)
    B-B.trace • (1:Mat)=!![1,o,0; o,l,0; 0,0,l] := by
  simp only [d.metric_value,show (1:Mat)⁻¹ = 1 by simp,Matrix.one_mul,secondForm,(shape_trace _ _).1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shapeMatrix,Matrix.sub_apply] <;> ring

theorem momentum_constraint (he : e≠0) (j : Axis) (z : SpaceTime) :
    GaugeExample.vacuumMomentum (d.fields κ e μ).X (d.secondForm κ e μ) j z =
      κ/2*matterMomentum e (d.fields κ e μ) j z := by
  have G (i j k : Axis) : spatialLeviCivita (d.fields κ e μ).X i j k z = 0 := by
    simp [spatialLeviCivita,fields,SpatialData.fields,spatialD]
  have Q : ContDiff ℝ ∞ (fun x => 1/2-d.longitudinal κ e μ x) :=
    contDiff_const.sub (d.smooth_longitudinal κ e μ)
  have D (i : Axis) (hi : i≠0) :
      spatialD (fun z => 1/2-d.longitudinal κ e μ (z.2 0)) z i = 0 := by
    simpa [hi] using SpatialData.axis_deriv Q z i
  have D1 := D 1 (by decide)
  have D2 := D 2 (by decide)
  simp only [one_div] at D1 D2
  have J := SpatialData.axis_deriv (d.smooth_offDiag κ) z
  have C (i : Axis) (b : ℝ) : spatialD (fun _ : SpaceTime => b) z i = 0 := by simp [spatialD]
  have O (x : ℝ) : deriv (d.offDiag κ) x =
      -(κ/2)*(deriv d.B x*d.L x+d.B x*deriv d.L x) :=
    ((((d.smoothB.differentiable (by simp) x).hasDerivAt.fun_mul
      (d.smoothL.differentiable (by simp) x).hasDerivAt).const_mul (-(κ/2))).deriv)
  simp only [GaugeExample.vacuumMomentum,d.mixed_value,G,zero_mul,sub_self,Finset.sum_const_zero,add_zero,
    d.matter_momentum κ e μ he]
  fin_cases j <;> simp (config := {decide := true}) [Fin.sum_univ_three,C,D1,D2,J,O]
  ring

theorem initial_hamiltonian (hk : κ ≠ 0) (t : ℝ) : continuumH κ e μ (d.fields κ e μ) t = 0 := by
  apply hamiltonian_of_scalar_constraint κ e μ t hk _ (d.regular κ e μ) (d.periodic κ e μ).X
    (fun x => d.secondForm κ e μ (t,x))
  · exact fun _ => d.symmetric κ e μ _
  · exact fun _ => rfl
  · exact fun _ => shift_config _ _
  · exact fun x => d.scalar_constraint κ e μ (t,x)

#print axioms scalar_constraint
#print axioms momentum_constraint
end EMKG.Full.Geometry.Charged.MagneticData
