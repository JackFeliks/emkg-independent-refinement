import GowdyCurvaturePolynomial
import GowdyBase

/-! Pointwise unrestricted curvature variation at the curved matter solution's
flat spatial metric with varying lapse. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical ScalarVariation
open scoped Matrix ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

theorem q_jet (m R g : ℝ) (i : Axis) :
    q (jetX m R g i) = if i=0 then diag3 (2*m^2*g) 0 0 else 0 := by
  by_cases h : i=0
  · simp only [jetX,if_pos h]
    exact q_packInitial _ (Matrix.diagonal_transpose _) _ _
  · simp only [jetX,if_neg h]
    ext a b; simp [q]

theorem n_jet (m R g : ℝ) (i : Axis) :
    N (jetX m R g i) = if i=0 then m*R*g else 0 := by
  by_cases h : i=0 <;> simp [jetX,h,show N 0=0 from rfl]

private theorem inv_entry (m R : ℝ) (hm : 0 < m) (hr : 0 < R) (i j : Axis) :
    inv (config m R) i j = diag3 ((m^2)⁻¹) R⁻¹ R⁻¹ i j := by
  unfold inv
  rw [inverse_config _ _ hm.ne' hr.ne']

theorem gamma_base (m R g : ℝ) (hm : 0 < m) (hr : 0 < R) (k i j : Axis) :
    gamma (config m R) (jetX m R g) k i j = if k=0 ∧ i=0 ∧ j=0 then g else 0 := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [gamma,inv_entry m R hm hr,q_jet,
      diag3,Matrix.diagonal_apply]; field_simp

private theorem K_base (m R g : ℝ) (hm : 0 < m) (hr : 0 < R) (k i j : Axis) :
    K (config m R) (jetX m R g) k i j = lapseSlot (m^2*R) g k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [K,inv_entry m R hm hr,q_jet,n_jet,
      vol_config _ _ hm hr,Fin.sum_univ_three,diag3,Matrix.diagonal_apply,lapseSlot,Longitudinal.weightValue] <;>
    field_simp <;> ring

private theorem weight_base (m R : ℝ) (hm : 0 < m) (hr : 0 < R) (i j : Axis) :
    N (config m R)*vol (config m R)*inv (config m R) i j = Longitudinal.weightValue (R^2) (m^2*R) i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {decide := true}) [inv_entry m R hm hr,vol_config _ _ hm hr,
      diag3,Longitudinal.weightValue] <;> field_simp

private theorem numerator_base (m R g : ℝ) (i j a : Axis) (h : i ≠ 0 ∨ j ≠ 0) :
    christoffelNumerator (jetX m R g) i j a = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp_all (config := {decide := true}) [christoffelNumerator,q_jet,diag3]

/-- Metric/lapse values, their unrestricted variations, and spatial variations
in all three directions are independent here. -/
theorem curvature_tangent (κ m R g : ℝ) (hm : 0 < m) (hr : 0 < R) (H : V) (DY : Axis → V) :
    HasDerivAt (fun r : ℝ => curvature κ (config m R+r • H) (fun a => jetX m R g a+r • DY a))
      (R*g*(2*q (DY 1) 0 1+2*q (DY 2) 0 2-q (DY 0) 1 1-q (DY 0) 2 2)/κ) 0 := by
  apply curvature_variation_with_gamma
  · rw [det_config]; positivity
  intro G T W hg ht hw hs ht' hg'
  rw [lapse_polynomial G T W (R^2) (m^2*R) g (fun k i j => (hg k i j).trans (gamma_base m R g hm hr k i j))
    (fun k i j => (ht k i j).trans (K_base m R g hm hr k i j))
    (fun i j => (hw i j).trans (weight_base m R hm hr i j)) hs]
  simp only [hg' 0 1 1 (fun _ => numerator_base _ _ _ _ _ _ (by decide)),
    hg' 0 2 2 (fun _ => numerator_base _ _ _ _ _ _ (by decide)),
    hg' 1 0 1 (fun _ => numerator_base _ _ _ _ _ _ (by decide)),
    hg' 2 0 2 (fun _ => numerator_base _ _ _ _ _ _ (by decide)),
    ht' 1 0 1 (by simp [jetX]),ht' 2 0 2 (by simp [jetX])]
  have sym (k i j : Axis) : q (DY k) j i = q (DY k) i j :=
    congrFun (congrFun (q_symmetric _) i) j
  simp (config := {decide := true}) [gamma,K,inv_entry m R hm hr,vol_config _ _ hm hr,
    Fin.sum_univ_three,diag3,Matrix.diagonal_apply,sym 1 0 1,sym 2 0 2]
  field_simp
  ring

end EMKG.Full.Geometry.Gowdy
