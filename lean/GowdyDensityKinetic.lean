import GowdyDensityModel
import GowdyDensityCalculus

/-! The ADM kinetic numerator on a diagonal background with unrestricted
metric and momentum variations. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical ScalarVariation
open scoped Matrix
set_option maxHeartbeats 2400000

def mixedVar (X P H W : V) (i j : Axis) :=
  sum fun a => affineQ X H i a * affineQ P W a j

def traceVar (X P H W : V) := sum fun i => mixedVar X P H W i i

def coreVar (X P H W : V) :=
  (sum fun i => sum fun j => mixedVar X P H W i j * mixedVar X P H W j i) -
    const (1/2)*traceVar X P H W*traceVar X P H W

theorem mixedVar_curve (X P H W : V) (i j : Axis) (r : ℝ) :
    (mixedVar X P H W i j).curve r = mix (X+r • H) (P+r • W) i j := by
  simp [mixedVar,affineQ_curve,mix]
theorem traceVar_curve (X P H W : V) (r : ℝ) :
    (traceVar X P H W).curve r = tr (X+r • H) (P+r • W) := by
  simp [traceVar,mixedVar_curve,tr]
theorem coreVar_curve (X P H W : V) (r : ℝ) :
    (coreVar X P H W).curve r =
      (∑ i,∑ j,mix (X+r • H) (P+r • W) i j*mix (X+r • H) (P+r • W) j i) -
        tr (X+r • H) (P+r • W)^2/2 := by
  simp [coreVar,mixedVar_curve,traceVar_curve]; ring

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

theorem kinetic_values (κ m R s : ℝ) (H W : V) (hκ : κ≠0) (hm : m≠0) (hR : R≠0) :
    let X := config m R
    let P := mom κ m R s
    (traceVar X P H W).value= -(2*s+2)/κ ∧
    (coreVar X P H W).value= -(2*s+1/2)/κ^2 ∧
    (coreVar X P H W).slope=
      (2*s*m^2*q W 0 0+R*(q W 1 1+q W 2 2)-
        2*s/(κ*m^2)*q H 0 0-(s+1/2)/(κ*R)*(q H 1 1+q H 2 2))/κ := by
  dsimp only
  let X := config m R
  let P := mom κ m R s
  have B := mixed_diag X P H W _ _ (q_config m R) (q_mom κ m R s)
  have D := mixed_entry X P H W _ _ (q_config m R) (q_mom κ m R s)
  change (traceVar X P H W).value=_ ∧ (coreVar X P H W).value=_ ∧ (coreVar X P H W).slope=_
  have tr : (traceVar X P H W).value = -(2*s+2)/κ := by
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

end EMKG.Full.Geometry.Gowdy
