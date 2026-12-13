import GowdyDensityKinetic
import GowdyFieldJets
import HomogeneousConstraints

/-! Derivative of the full ADM kinetic quadratic form for two scale factors.
The test matrices can have arbitrary off-diagonal entries. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Hamilton
open Physical ScalarVariation Gowdy
open scoped Matrix
set_option maxHeartbeats 2400000

def momentum (κ m R v w : ℝ) :=
  diagPack (-w/(κ*m^2)) (-(v+w/2)/(κ*R)) (-(v+w/2)/(κ*R)) 0

@[simp] theorem momentum_q (κ m R v w : ℝ) :
    q (momentum κ m R v w) =
      diag3 (-w/(κ*m^2)) (-(v+w/2)/(κ*R)) (-(v+w/2)/(κ*R)) :=
  q_packInitial _ (Matrix.diagonal_transpose _) _ _

private theorem mixed_diag (X P H W : V) (a b : Spatial)
    (hx : q X = Matrix.diagonal a) (hp : q P = Matrix.diagonal b) (i j : Axis) :
    (mixedVar X P H W i j).value = if i=j then a i*b i else 0 := by
  by_cases h : i=j
  · subst j; simp [mixedVar,affineQ,hx,hp,Matrix.diagonal_apply,ite_mul,mul_ite]
  · simp [mixedVar,affineQ,hx,hp,Matrix.diagonal_apply,ite_mul,mul_ite,h]
private theorem mixed_entry (X P H W : V) (a b : Spatial)
    (hx : q X = Matrix.diagonal a) (hp : q P = Matrix.diagonal b) (i : Axis) :
    (mixedVar X P H W i i).slope=q H i i*b i+a i*q W i i := by
  simp [mixedVar,affineQ,hx,hp,Matrix.diagonal_apply,ite_mul,mul_ite,Finset.sum_add_distrib]


theorem kinetic_values (κ m R v w : ℝ) (H W : V) (hκ : κ≠0) (hm : m≠0) (hR : R≠0) :
    let X := Gowdy.config m R
    let P := momentum κ m R v w
    (traceVar X P H W).value= -(2*v+2*w)/κ ∧
    (coreVar X P H W).value= -(2*v*w+w^2/2)/κ^2 ∧
    (coreVar X P H W).slope=
      (2*v*m^2*q W 0 0+w*R*(q W 1 1+q W 2 2)-
        2*v*w/(κ*m^2)*q H 0 0-w*(v+w/2)/(κ*R)*(q H 1 1+q H 2 2))/κ := by
  dsimp only
  let X := Gowdy.config m R
  let P := momentum κ m R v w
  change (traceVar X P H W).value=_ ∧ (coreVar X P H W).value=_ ∧ (coreVar X P H W).slope=_
  have B := mixed_diag X P H W _ _ (q_config m R) (momentum_q κ m R v w)
  have D := mixed_entry X P H W _ _ (q_config m R) (momentum_q κ m R v w)
  have tr : (traceVar X P H W).value = -(2*v+2*w)/κ := by
    simp [traceVar,B,Fin.sum_univ_three]
    field_simp
    ring
  refine ⟨tr,?_,?_⟩
  · simp (config := {decide := true}) [coreVar,B,tr,Fin.sum_univ_three]
    field_simp
    ring
  · simp (config := {decide := true}) [coreVar,B,traceVar,D,Fin.sum_univ_three]
    field_simp
    ring

end EMKG.Full.Geometry.Charged.Hamilton
