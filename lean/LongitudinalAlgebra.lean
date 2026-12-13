import LongitudinalFields
import VacuumVariation

/-! Coordinate values of the full ADM connection, inverse-metric density
derivative and momentum work on a longitudinal flat chart. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal
open Physical Matrix
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000

def metricInv (m : ℝ) : Mat := Matrix.diagonal fun i => if i=0 then (m^2)⁻¹ else 1
def metricTangent (m mx : ℝ) : Mat := Matrix.diagonal fun i => if i=0 then 2*m*mx else 0
def tangent (m mx bx : ℝ) : V := packInitial (metricTangent m mx,0,beta bx)
def spatialJet (m mx bx : ℝ) (i : Axis) : V := if i=0 then tangent m mx bx else 0

@[simp] theorem q_config (m b : ℝ) : q (config m b) = metric m :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _
@[simp] theorem N_config (m b : ℝ) : N (config m b) = 1 := rfl
@[simp] theorem shift_config (m b : ℝ) : shift (config m b) = beta b := shift_packInitial _ _ _
@[simp] theorem q_tangent (m mx bx : ℝ) : q (tangent m mx bx) = metricTangent m mx :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _
@[simp] theorem N_tangent (m mx bx : ℝ) : N (tangent m mx bx) = 0 := rfl
@[simp] theorem shift_tangent (m mx bx : ℝ) : shift (tangent m mx bx) = beta bx := shift_packInitial _ _ _

theorem q_spatialJet (m mx bx : ℝ) (a : Axis) :
    q (spatialJet m mx bx a) = if a=0 then metricTangent m mx else 0 := by
  by_cases h : a=0 <;> simp [spatialJet,h]
  ext i j; simp [q]

theorem lapse_jet (m mx bx : ℝ) (a : Axis) : N (spatialJet m mx bx a) = 0 := by
  by_cases h : a=0 <;> simp [spatialJet,h,show N 0=0 from rfl]
theorem beta_jet (m mx bx : ℝ) (a : Axis) : shift (spatialJet m mx bx a) = if a=0 then beta bx else 0 := by
  by_cases h : a=0 <;> simp [spatialJet,h,show shift 0=0 from rfl]

theorem det_metric (m : ℝ) : (metric m).det = m^2 := by simp [metric,Matrix.det_diagonal]
theorem inverse_metric (m : ℝ) (hm : m≠0) : (metric m)⁻¹ = metricInv m := by
  apply Matrix.inv_eq_right_inv
  rw [metric,metricInv,Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp (config := {decide := true}) [hm]

@[simp] theorem inv_config (m b : ℝ) (hm : m ≠ 0) (i j : Axis) : inv (config m b) i j = metricInv m i j := by
  change (q (config m b))⁻¹ i j = _
  rw [q_config,inverse_metric m hm]
theorem vol_config (m b : ℝ) (hm : 0 < m) : vol (config m b) = m := by
  simp [vol,det_metric,Real.sqrt_sq hm.le]

theorem gamma_config (m b mx bx : ℝ) (hm : m≠0) (k i j : Axis) :
    gamma (config m b) (spatialJet m mx bx) k i j = if k=0 ∧ i=0 ∧ j=0 then mx/m else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [gamma,q_spatialJet,metricTangent,metricInv,
      Matrix.diagonal_apply,hm]
  field_simp

theorem gamma_trace (m b mx bx : ℝ) (hm : m≠0) (i : Axis) :
    contractedSpatialGamma (config m b) (spatialJet m mx bx) i = beta (mx/m^3) i := by
  fin_cases i <;> simp (config := {decide := true}) [contractedSpatialGamma,gamma_config _ _ _ _ hm,
    hm,metricInv,Matrix.diagonal_apply,beta,Fin.sum_univ_three]
  field_simp

theorem K_config (m b mx bx : ℝ) (hm : 0 < m) (k i j : Axis) :
    K (config m b) (spatialJet m mx bx) k i j =
      if k=0 ∧ i=j then (if i=0 then -mx/m^2 else mx) else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [K,lapse_jet,q_spatialJet,metricTangent,metricInv,
      Matrix.diagonal_apply,hm.ne',vol_config _ _ hm] <;> field_simp
  ring

theorem longitudinal_work (m b mx bx : ℝ) (hm : 0 < m) (W : V) :
    ⟪tangent m (b*mx+m*bx) (b*bx+mx/m^3), W⟫ =
      vacuumWork (config m b) (spatialJet m mx bx) W := by
  have move : transport (config m b) W (spatialJet m mx bx) =
      q W 0 0 * (2*m*(b*mx+m*bx)) := by
    simp (config := {decide := true}) [transport,q_spatialJet,beta_jet,beta,metric,metricTangent,
      Matrix.diagonal_apply,Fin.sum_univ_three]
    left
    ring
  have drive (i : Axis) : shiftTransport (config m b) (spatialJet m mx bx) i = beta (b*bx+mx/m^3) i := by
    simp only [shiftTransport,gamma_trace _ _ _ _ hm.ne',lapse_jet,shift_config,N_config,mul_zero,
      Finset.sum_const_zero,one_mul,one_pow,sub_zero,beta_jet]
    fin_cases i <;> simp (config := {decide := true}) [beta]
  rw [vacuumWork,move]
  simp only [lapseTransport,lapse_jet,mul_zero,Finset.sum_const_zero,add_zero,drive]
  simp [tangent,packInitial,bounded,metricTangent,beta,PiLp.inner_apply,
    RCLike.inner_apply,Fin.sum_univ_succ,shift,q,index]

#print axioms K_config
#print axioms longitudinal_work
end EMKG.Full.Geometry.Longitudinal
