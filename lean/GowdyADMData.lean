import GowdyFieldJets
import GowdyProfiles
import GaugeExample

/-! Initial data, their canonical momenta, and the scalar's normal energy. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Repair.Midpoint Repair.Midpoint.Gauge Real
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1800000

theorem diag3_mul (a b c x y w : ℝ) :
    diag3 a b c * diag3 x y w = diag3 (a*x) (b*y) (c*w) := by
  unfold diag3
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem diag3_trace (a b c : ℝ) : (diag3 a b c).trace = a+b+c := by
  simp [diag3,Matrix.trace,Fin.sum_univ_three,add_assoc]

namespace Profile
variable {κ : ℝ} (d : Profile κ)

def secondForm (z : SpaceTime) : Mat :=
  diag3 ((d.m z)^2 * dt d.u z / (d.m z*rad z))
    (rad z/(2*(d.m z*rad z))) (rad z/(2*(d.m z*rad z)))

theorem second_symmetric (z : SpaceTime) : (d.secondForm z).transpose=d.secondForm z :=
  Matrix.diagonal_transpose _

theorem matter_energy (e : ℝ) (z : SpaceTime) :
    normalMatterEnergy e 0 d.fields z =
      ((dt d.φ z)^2+(rad z)^2*(dx d.φ z)^2)/(2*(d.m z*rad z)^2) := by
  have hm : 0<d.m z := exp_pos _
  have hr : 0<rad z := exp_pos _
  have de (i j : Axis) : spatialD (d.fields.A i) z j=0 := by simp [fields,spatialD,Pi.zero_def]
  unfold normalMatterEnergy
  simp only [d.spatial_phi,de,sub_self,mul_zero,Finset.sum_const_zero,zero_div,add_zero]
  have iv (i j : Axis) : inv (d.fields.X z) i j=diag3 ((d.m z)^2)⁻¹ (rad z)⁻¹ (rad z)⁻¹ i j := by
    change (q (config _ _))⁻¹ i j=_
    rw [inverse_config _ _ hm.ne' hr.ne']
  simp only [iv]
  simp (config := {decide := true}) [fields,chargedD,dot,vol_config _ _ hm hr,diag3]
  field_simp

theorem gauss (e : ℝ) (z : SpaceTime) : continuumGauss e d.fields z=0 := by
  simp [continuumGauss,fields,Pi.zero_def,spatialD,charge]

theorem shape_value (z : SpaceTime) :
    shape (d.fields.X z) (d.secondForm z) =
      diag3 (dt d.u z/(d.m z*rad z)) (1/(2*(d.m z*rad z))) (1/(2*(d.m z*rad z))) := by
  have hm : d.m z ≠ 0 := (exp_pos _).ne'
  have hr : rad z ≠ 0 := (exp_pos _).ne'
  change d.secondForm z*(q (config _ _))⁻¹=_
  rw [secondForm,inverse_config _ _ hm hr,diag3_mul]
  congr 1 <;> field_simp

theorem initial_momentum (hk : κ ≠ 0) (z : SpaceTime) :
    d.fields.P z = initialMomentum κ (d.fields.X z) (d.secondForm z) := by
  have hm : 0<d.m z := exp_pos _
  have hr : 0<rad z := exp_pos _
  unfold initialMomentum admPi
  rw [d.shape_value,diag3_trace]
  rw [show (q (d.fields.X z))⁻¹ = _ from inverse_config _ _ hm.ne' hr.ne',
    secondForm,diag3_mul,diag3_mul]
  rw [show vol (d.fields.X z)=_ from vol_config _ _ hm hr]
  change packInitial (_,0,0) = packInitial (_,0,0)
  apply congrArg packInitial
  apply congrArg (fun M : Mat => (M,(0:ℝ),(0:Axis → ℝ)))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag3,Matrix.sub_apply] <;> field_simp <;> ring

end Profile
end EMKG.Full.Geometry.Gowdy
