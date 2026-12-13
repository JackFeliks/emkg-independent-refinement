import InitialDataLift

/-! ADM configuration and first spatial jet for the Cartesian transverse
shear. The shear displacement points along coordinate 0 and varies along
coordinate 1 of the three-torus. -/
noncomputable section
namespace EMKG.Full.Geometry.Shear
open Physical Matrix
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1500000

def metric (w : ℝ) : Mat := !![1,w,0;w,1+w^2,0;0,0,1]
def metricInv (w : ℝ) : Mat := !![1+w^2,-w,0;-w,1,0;0,0,1]
def beta (b : ℝ) : Spatial := ![b,0,0]
def config (w b : ℝ) : V := packInitial (metric w,1,beta b)
def fields (w b : SpaceTime → ℝ) : Fields where
  X := fun z => config (w z) (b z)
  P _ := 0
  A _ _ := 0
  E _ _ := 0
  φ _ := 0
  p _ := 0

def metricTangent (w dw : ℝ) : Mat := !![0,dw,0;dw,2*w*dw,0;0,0,0]
def configTangent (w dw db : ℝ) : V := packInitial (metricTangent w dw,0,beta db)
def spatialJet (w dw db : ℝ) (i : Axis) : V := if i=1 then configTangent w dw db else 0

theorem metric_symmetric (w : ℝ) : (metric w).transpose = metric w := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem metricTangent_symmetric (w dw : ℝ) : (metricTangent w dw).transpose = metricTangent w dw := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem q_config (w b : ℝ) : q (config w b) = metric w :=
  q_packInitial _ (metric_symmetric _) _ _
@[simp] theorem N_config (w b : ℝ) : N (config w b) = 1 := rfl
@[simp] theorem shift_config (w b : ℝ) : shift (config w b) = beta b := shift_packInitial _ _ _
@[simp] theorem q_configTangent (w dw db : ℝ) : q (configTangent w dw db) = metricTangent w dw :=
  q_packInitial _ (metricTangent_symmetric _ _) _ _
@[simp] theorem N_configTangent (w dw db : ℝ) : N (configTangent w dw db) = 0 := rfl
@[simp] theorem shift_configTangent (w dw db : ℝ) : shift (configTangent w dw db) = beta db := shift_packInitial _ _ _

theorem det_metric (w : ℝ) : (metric w).det = 1 := by
  simp [metric,Matrix.det_fin_three]
  ring

theorem inverse_metric (w : ℝ) : (metric w)⁻¹ = metricInv w := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,metric,metricInv,Fin.sum_univ_three] <;> ring

@[simp] theorem inv_config (w b : ℝ) (i j : Axis) : inv (config w b) i j = metricInv w i j := by
  change (q (config w b))⁻¹ i j = metricInv w i j
  rw [q_config,inverse_metric]
@[simp] theorem vol_config (w b : ℝ) : vol (config w b) = 1 := by simp [vol,det_metric]

theorem metric_posDef (w : ℝ) : (metric w).PosDef := by
  let L : Mat := !![1,w,0;0,1,0;0,0,1]
  have id : L.transpose * L = metric w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L,metric,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  have det : L.det ≠ 0 := by simp [L,Matrix.det_fin_three]
  have hL : Function.Injective L.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr det))
  rw [← id,← Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa only [Matrix.mul_one] using (Matrix.PosDef.one : (1:Mat).PosDef).conjTranspose_mul_mul_same hL

theorem timelike_config (w b : ℝ) : Timelike (config w b) ↔ |b| < 1 := by
  simp [Timelike,beta,metric,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  constructor
  · intro h
    rw [abs_lt]
    constructor <;> nlinarith
  · intro h
    rw [abs_lt] at h
    nlinarith [mul_pos (by linarith [h.1] : 0 < 1+b) (by linarith [h.2] : 0 < 1-b)]

theorem q_spatialJet (w dw db : ℝ) (a : Axis) :
    q (spatialJet w dw db a) = if a=1 then metricTangent w dw else 0 := by
  by_cases h : a=1 <;> simp [spatialJet,h]
  ext i j; simp [q]

theorem gamma_config (w b dw db : ℝ) (k i j : Axis) :
    gamma (config w b) (spatialJet w dw db) k i j = if k=0 ∧ i=1 ∧ j=1 then dw else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [gamma,Fin.sum_univ_three,q_spatialJet,metricTangent,metricInv] <;> ring

theorem gamma_trace (w b dw db : ℝ) (i : Axis) :
    (∑ j, ∑ k, inv (config w b) j k * gamma (config w b) (spatialJet w dw db) i j k) =
      beta dw i := by
  fin_cases i <;> simp (config := {decide := true}) [gamma_config,beta,metricInv,Fin.sum_univ_three]

#print axioms gamma_config
#print axioms metric_posDef
end EMKG.Full.Geometry.Shear
