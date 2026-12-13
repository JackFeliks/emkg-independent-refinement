import GowdyDensityModel
import GowdyDensityCalculus

/-! Full Maxwell and charged scalar variations at a real background with
arbitrary scalar value and unrestricted electromagnetic and imaginary tests. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical ScalarVariation Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def matterDensity (e : ℝ) (J : OJet) :=
  let X := J.1.1
  let E := J.2.2.1.2
  let B := J.2.2.2.2
  let p := J.2.1.2
  let w := fun i => chargedD e (J.2.2.1.1 i) J.2.1.1 (J.2.2.2.1.2 i)
  N X * (((∑ i,∑ j,q X i j*E i*E j)+dot p p)/(2*vol X) +
    vol X / 4 * (∑ i,∑ j,∑ k,∑ l,inv X i k*inv X j l*B i j*B k l) +
    vol X / 2 * (∑ i,∑ j,inv X i j*dot (w i) (w j))) +
  ∑ i,shift X i*((∑ j,E j*B i j)+dot p (w i))

private def amp (u : ℝ) := affine 0 u
def directionSpeed (g : ℝ) (i : Axis) := if i=0 then g else 0
private def realGrad (e g : ℝ) (U : OJet) (i : Axis) :=
  affine (directionSpeed g i) (U.2.2.2.1.2 i).1 -
    const e*amp (U.2.2.1.1 i)*amp U.2.1.1.2
private def imagGrad (e a : ℝ) (U : OJet) (i : Axis) :=
  amp (U.2.2.2.1.2 i).2 + const e*amp (U.2.2.1.1 i)*affine a U.2.1.1.1
private def scalarProd (a b c d : ScalarVariation) := a*c+b*d

def matterKineticVar (X : V) (p : ℝ) (U : OJet) :=
  (sum fun i => sum fun j => affineQ X U.1.1 i j * amp (U.2.2.1.2 i) * amp (U.2.2.1.2 j)) +
  scalarProd (affine p U.2.1.2.1) (amp U.2.1.2.2) (affine p U.2.1.2.1) (amp U.2.1.2.2)

private def magneticVar (I : Axis → Axis → ScalarVariation) (U : OJet) :=
  sum fun i => sum fun j => sum fun k => sum fun l => I i k*I j l*amp (U.2.2.2.2 i j)*amp (U.2.2.2.2 k l)
private def gradientVar (I : Axis → Axis → ScalarVariation) (e a g : ℝ) (U : OJet) :=
  sum fun i => sum fun j => I i j *
    scalarProd (realGrad e g U i) (imagGrad e a U i) (realGrad e g U j) (imagGrad e a U j)
def matterSpatialVar (I : Axis → Axis → ScalarVariation) (e a g : ℝ) (U : OJet) :=
  const (1/4)*magneticVar I U + const (1/2)*gradientVar I e a g U

def matterShiftVar (X : V) (e a p g : ℝ) (U : OJet) :=
  sum fun i => affineShift X U.1.1 i *
    ((sum fun j => amp (U.2.2.1.2 j)*amp (U.2.2.2.2 i j)) +
      scalarProd (affine p U.2.1.2.1) (amp U.2.1.2.2) (realGrad e g U i) (imagGrad e a U i))

theorem matter_values (m R e a p g : ℝ) (hm : 0 < m) (hr : 0 < R) (U : OJet)
    (I : Axis → Axis → ScalarVariation)
    (iv : ∀ i j,(I i j).value=inv (config m R) i j)
    (i0 : (I 0 0).slope= -q U.1.1 0 0/m^4) :
    let V := matterKineticVar (config m R) p U
    let B := matterSpatialVar I e a g U
    let T := matterShiftVar (config m R) e a p g U
    V.value=p^2 ∧ V.slope=2*p*U.2.1.2.1 ∧ B.value=g^2/(2*m^2) ∧
      B.slope= -(g^2*q U.1.1 0 0)/(2*m^4)+g*(U.2.2.2.1.2 0).1/m^2 ∧
      T.slope=shift U.1.1 0*p*g := by
  dsimp only
  have ivd (i j : Axis) : (I i j).value=diag3 ((m^2)⁻¹) R⁻¹ R⁻¹ i j := by
    rw [iv,Physical.inv,inverse_config _ _ hm.ne' hr.ne']
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [matterKineticVar,scalarProd,amp,pow_two]
  · simp [matterKineticVar,scalarProd,amp]; ring
  · simp (config := {decide := true}) [matterSpatialVar,magneticVar,gradientVar,scalarProd,
      amp,realGrad,imagGrad,ivd,directionSpeed,diag3]
    ring
  · simp (config := {decide := true}) [matterSpatialVar,magneticVar,gradientVar,scalarProd,
      amp,realGrad,imagGrad,ivd,i0,directionSpeed,Fin.sum_univ_three,diag3]
    ring
  · simp (config := {decide := true}) [matterShiftVar,scalarProd,amp,affineShift,realGrad,imagGrad,
      directionSpeed]
    ring

theorem matter_curve (κ m R s k e a p g : ℝ) (U : OJet) (r : ℝ) (hd : 0 < (q (config m R)).det) :
    let X := config m R
    let v := volumeVar X U.1.1 hd
    let n := affineN X U.1.1
    let I := inverseVar X U.1.1 hd
    matterDensity e (modelJet κ m R s k a p g + r • U) =
      n.curve r * ((matterKineticVar X p U).curve r/(2*v.curve r) +
        v.curve r*(matterSpatialVar I e a g U).curve r) +
        (matterShiftVar X e a p g U).curve r := by
  dsimp only
  simp only [matterDensity,modelJet,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,
    zero_add,smul_eq_mul,chargedD,dot,
    matterKineticVar,matterSpatialVar,magneticVar,gradientVar,matterShiftVar,scalarProd,amp,
    realGrad,imagGrad,curve_sum,curve_mul,curve_add,curve_sub,curve_const,curve_affine,
    affineQ_curve,affineShift_curve,affineN_curve,volumeVar_curve,inverseVar_curve,directionSpeed]
  ring

end EMKG.Full.Geometry.Gowdy
