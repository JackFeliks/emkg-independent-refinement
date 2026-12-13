import ChargedSpatialData

/-! The inhomogeneous charged slice satisfies all five constraint equations,
with the gravitational momentum and normal matter flux evaluated separately. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Gowdy Repair.Midpoint Repair.Midpoint.Gauge Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 2200000

/-- Normal matter momentum obtained from the coefficient of shift in the
continuum density, divided by the spatial volume density. -/
def matterMomentum (e : ℝ) (b : Fields) (j : Axis) (z : SpaceTime) :=
  ((∑ i, b.E i z * (spatialD (b.A i) z j-spatialD (b.A j) z i)) +
    dot (b.p z) (chargedD e (b.A j z) (b.φ z) (spatialD b.φ z j))) / vol (b.X z)

namespace SpatialData
variable (d : SpatialData) (κ e μ : ℝ)

theorem matter_energy (z : SpaceTime) :
    normalMatterEnergy e μ (d.fields κ e μ) z = d.energy e μ (z.2 0) := by
  have V : vol ((d.fields κ e μ).X z) = 1 := by
    change vol (Gowdy.config 1 1)=_
    rw [vol_config _ _ zero_lt_one zero_lt_one,one_mul]
  have A (i j : Axis) : spatialD ((d.fields κ e μ).A i) z j = 0 := by simp [fields,spatialD]
  have D (i : Axis) : spatialD (d.fields κ e μ).φ z i = 0 := by simp [fields,spatialD]
  simp only [normalMatterEnergy,d.metric_value,A,D,V,sub_self,mul_zero,
    Finset.sum_const_zero,zero_div,add_zero]
  simp (config := {decide := true}) [fields,chargedD,dot,energy]
  ring

theorem scalar_constraint (z : SpaceTime) :
    scalarConstraint κ e μ (d.fields κ e μ) (d.secondForm κ e μ z) z = 0 := by
  have S : spatialScalar (d.fields κ e μ).X z = 0 := by
    have G : spatialLeviCivita (d.fields κ e μ).X = 0 := by
      funext a i j p
      simp [spatialLeviCivita,fields,spatialD]
    simp [spatialScalar,spatialRicci,G,ricciProduct,spatialD,Pi.zero_def]
  simp only [scalarConstraint,S,shape,d.metric_value,show (1:Mat)⁻¹ = 1 by simp,Matrix.mul_one,
    d.matter_energy,secondForm,diag3_trace,diag3_mul,longitudinal]
  ring

theorem matter_momentum (j : Axis) (z : SpaceTime) :
    matterMomentum e (d.fields κ e μ) j z = 0 := by
  simp [matterMomentum,fields,spatialD,chargedD,dot]

private theorem mixed_value (z : SpaceTime) :
    let B := (q ((d.fields κ e μ).X z))⁻¹*d.secondForm κ e μ z
    let l := 1/2-d.longitudinal κ e μ (z.2 0)
    B-B.trace • (1:Mat)=diag3 1 l l := by
  simp only [d.metric_value,show (1:Mat)⁻¹ = 1 by simp,Matrix.one_mul,secondForm,diag3_trace]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3,Matrix.sub_apply] <;> ring

theorem momentum_constraint (j : Axis) (z : SpaceTime) :
    GaugeExample.vacuumMomentum (d.fields κ e μ).X (d.secondForm κ e μ) j z = 0 := by
  have G (i j k : Axis) : spatialLeviCivita (d.fields κ e μ).X i j k z = 0 := by
    simp [spatialLeviCivita,fields,spatialD]
  have Q : ContDiff ℝ ∞ (fun x => 1/2-d.longitudinal κ e μ x) :=
    contDiff_const.sub (d.smooth_longitudinal κ e μ)
  have D (i : Axis) (hi : i≠0) :
      spatialD (fun z => 1/2-d.longitudinal κ e μ (z.2 0)) z i = 0 := by
    simpa [hi] using axis_deriv Q z i
  have D1 := D 1 (by decide)
  have D2 := D 2 (by decide)
  simp only [one_div] at D1 D2
  have C (i : Axis) (b : ℝ) : spatialD (fun _ : SpaceTime => b) z i = 0 := by simp [spatialD]
  simp only [GaugeExample.vacuumMomentum,d.mixed_value,G,zero_mul,sub_self,Finset.sum_const_zero,add_zero]
  fin_cases j <;> simp (config := {decide := true})
    [diag3,Fin.sum_univ_three,C,D1,D2]

theorem initial_hamiltonian (hk : κ ≠ 0) (t : ℝ) : continuumH κ e μ (d.fields κ e μ) t = 0 := by
  apply hamiltonian_of_scalar_constraint κ e μ t hk _ (d.regular κ e μ) (d.periodic κ e μ).X
    (fun x => d.secondForm κ e μ (t,x))
  · exact fun _ => Matrix.diagonal_transpose _
  · exact fun _ => rfl
  · exact fun _ => shift_config _ _
  · exact fun x => d.scalar_constraint κ e μ (t,x)

end SpatialData

/-- No axial mean-charge correction is hidden in the continuous periodic data. -/
theorem sine_charge (κ e μ : ℝ) (he : e≠0) (z : SpaceTime) :
    let b := sineData.fields κ e μ
    e * charge (b.p z) (b.φ z) = -cos (z.2 0) := by
  simp [SpatialData.fields,charge,sineData,Real.deriv_sin]
  field_simp

theorem sine_nonuniform (κ μ : ℝ) :
    let b := sineData.fields κ 2 μ
    (2 * charge (b.p (0,0)) (b.φ (0,0)) = -1) ∧
    (2 * charge (b.p (0,fun _ => π)) (b.φ (0,fun _ => π)) = 1) ∧
    normalMatterEnergy 2 μ b (0,0) < normalMatterEnergy 2 μ b (0,fun _ => π/2) := by
  dsimp only
  rw [sine_charge κ 2 μ (by norm_num),sine_charge κ 2 μ (by norm_num),
    sineData.matter_energy,sineData.matter_energy]
  simp [SpatialData.energy,sineData,Real.deriv_sin]
  linarith

#print axioms SpatialData.scalar_constraint
#print axioms SpatialData.momentum_constraint
#print axioms SpatialData.initial_hamiltonian
#print axioms sine_nonuniform
end EMKG.Full.Geometry.Charged
