import GowdyADMData
import GowdyCurvatureTangent

/-! Intrinsic curvature, extrinsic curvature and stress constraints
at every point of the smooth plane-symmetric scalar development. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1800000

namespace Profile
variable {κ : ℝ} (d : Profile κ)

private def connectionSlot : SpatialConnection := fun a i j =>
  if a=0 ∧ i=0 ∧ j=0 then dx d.u else (fun _ => 0)

private theorem actual_connection (hk : κ ≠ 0) : spatialLeviCivita d.fields.X=d.connectionSlot := by
  funext a i j z
  rw [spatialLeviCivita_eq_gamma _ (d.regular hk).X,d.spatial_jet hk]
  change gamma (config _ _) _ _ _ _=_
  rw [gamma_base (d.m z) (rad z) _ (exp_pos _) (exp_pos _)]
  by_cases h : a=0 ∧ i=0 ∧ j=0 <;> simp [connectionSlot,h]

theorem intrinsic_ricci (hk : κ ≠ 0) (i j : Axis) (z : SpaceTime) :
    spatialRicci (spatialLeviCivita d.fields.X) i j z = 0 := by
  rw [d.actual_connection hk]
  have side (a : Axis) (h : a≠0) : spatialD (dx d.u) z a=0 :=
    inactive_dx d.smoothU a (fun w => d.inactiveU w a h) z
  have one := side 1 (by decide)
  have two := side 2 (by decide)
  have dc (a : Axis) : spatialD (fun _ : SpaceTime => (0:ℝ)) z a=0 := by simp [spatialD]
  fin_cases i <;> fin_cases j <;> simp [spatialRicci,ricciProduct,connectionSlot,Fin.sum_univ_three,one,two,dc]

theorem scalar_constraint (hk : κ ≠ 0) (e : ℝ) (z : SpaceTime) :
    scalarConstraint κ e 0 d.fields (d.secondForm z) z = 0 := by
  have hm : d.m z ≠ 0 := (exp_pos _).ne'
  have hr : rad z ≠ 0 := (exp_pos _).ne'
  simp only [scalarConstraint,spatialScalar,d.intrinsic_ricci hk,mul_zero,Finset.sum_const_zero,zero_add,
    d.shape_value,diag3_trace,diag3_mul,d.matter_energy,d.timeU]
  field_simp
  ring

private def longitudinalStress (z : SpaceTime) : ℝ := -1/(d.m z*rad z)
private def transverseStress (z : SpaceTime) : ℝ := -(dt d.u z+1/2)/(d.m z*rad z)
private def mixedStress (z : SpaceTime) : Mat :=
  diag3 (d.longitudinalStress z) (d.transverseStress z) (d.transverseStress z)

private theorem mixed_value (z : SpaceTime) :
    let B := (q (d.fields.X z))⁻¹*d.secondForm z
    B-B.trace • (1:Mat)=d.mixedStress z := by
  have hm : d.m z ≠ 0 := (exp_pos _).ne'
  have hr : rad z ≠ 0 := (exp_pos _).ne'
  dsimp only
  rw [show (q (d.fields.X z))⁻¹=_ from inverse_config _ _ hm hr,secondForm,diag3_mul,diag3_trace]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [mixedStress,longitudinalStress,transverseStress,diag3,
      Matrix.sub_apply] <;> field_simp
  ring

private theorem stress_longitudinal (z : SpaceTime) :
    spatialD d.longitudinalStress z 0 = dx d.u z/(d.m z*rad z) := by
  have sm : ContDiff ℝ ∞ d.m := d.smoothU.exp
  have nz (y : SpaceTime) : d.m y*rad y ≠ 0 := mul_ne_zero (exp_pos _).ne' (exp_pos _).ne'
  have hs : ContDiff ℝ ∞ d.longitudinalStress := contDiff_const.div (sm.mul smooth_rad) nz
  have D := line_derivative hs z (direction 0)
  have L := d.line_m z (direction 0)
  have R := line_derivative smooth_rad z (direction 0)
  have F := (hasDerivAt_const (0:ℝ) (-1:ℝ)).div (L.fun_mul R) (by simpa using nz z)
  have E := D.unique F
  simp only [zero_smul,add_zero,rad_direction,show (direction 0).1=(0:ℝ) from rfl,mul_zero,add_zero,zero_mul,zero_sub] at E
  change fderiv ℝ d.longitudinalStress z (direction 0) = _
  rw [E]
  unfold dx spatialD
  field_simp [(exp_pos _ : 0<d.m z).ne',(exp_pos _ : 0<rad z).ne']

private theorem stress_transverse (a : Axis) (h : a≠0) (z : SpaceTime) :
    spatialD d.transverseStress z a=0 := by
  have sm : ContDiff ℝ ∞ d.m := d.smoothU.exp
  have nz (y : SpaceTime) : d.m y*rad y ≠ 0 := mul_ne_zero (exp_pos _).ne' (exp_pos _).ne'
  have hs : ContDiff ℝ ∞ d.transverseStress :=
    ((smooth_dt d.smoothU).add contDiff_const).neg.div (sm.mul smooth_rad) nz
  have D := line_derivative hs z (direction a)
  have L := d.line_m z (direction a)
  have R := line_derivative smooth_rad z (direction a)
  have T := line_derivative (smooth_dt d.smoothU) z (direction a)
  have F := (T.add_const (1/2:ℝ)).neg.div (L.fun_mul R) (by simpa using nz z)
  have E := D.unique F
  have ht : fderiv ℝ (dt d.u) z (direction a)=0 := inactive_dt d.smoothU a (fun w => d.inactiveU w a h) z
  have hu : fderiv ℝ d.u z (direction a)=0 := d.inactiveU z a h
  simpa only [spatialD,zero_smul,add_zero,rad_direction,show (direction a).1=(0:ℝ) from rfl,ht,hu,
    neg_zero,zero_mul,mul_zero,sub_zero,add_zero,zero_div] using E

theorem momentum_constraint (hk : κ ≠ 0) (j : Axis) (z : SpaceTime) :
    GaugeExample.vacuumMomentum d.fields.X d.secondForm j z =
      κ/2*(dt d.φ z/(d.m z*rad z))*spatialD d.φ z j := by
  simp only [GaugeExample.vacuumMomentum,d.mixed_value,d.actual_connection hk]
  have dc (a : Axis) : spatialD (fun _ : SpaceTime => (0:ℝ)) z a=0 := by simp [spatialD]
  have zero := d.stress_longitudinal z
  have one := d.stress_transverse 1 (by decide) z
  have two := d.stress_transverse 2 (by decide) z
  have p1 := d.inactivePhi z 1 (by decide)
  have p2 := d.inactivePhi z 2 (by decide)
  fin_cases j <;> simp (config := {decide := true}) [connectionSlot,mixedStress,diag3,Fin.sum_univ_three,
    dc,zero,one,two,p1,p2,Matrix.diagonal_apply,d.spaceU]
  change κ/2*dt d.φ z*dx d.φ z/(d.m z*rad z)=κ/2*(dt d.φ z/(d.m z*rad z))*dx d.φ z
  ring

#print axioms scalar_constraint
#print axioms momentum_constraint
end Profile
end EMKG.Full.Geometry.Gowdy
