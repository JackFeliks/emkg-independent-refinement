import GowdyDensityMatter
import GowdyDensityKinetic

/-! The Hamiltonian constraint cancels the lapse test and collects the
volume variations in the ADM kinetic and matter terms. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical ScalarVariation
open scoped Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def coreWork (κ m R s p g : ℝ) (U : OJet) :=
  let H := U.1.1
  let W := U.1.2.1
  2*s*m^2*q W 0 0+R*(q W 1 1+q W 2 2) - 2*s/(κ*m^2)*q H 0 0 +
  (-(s+1/2)/(κ*R) + R*g^2/2)*(q H 1 1+q H 2 2) + p*U.2.1.2.1 +
  R^2*g*(U.2.2.2.1.2 0).1 + p*g*shift H 0

theorem core_variation (κ m R s k e a p g : ℝ) (U : OJet)
    (hκ : κ≠0) (hm : 0 < m) (hr : 0 < R) (con : 4*s+1=κ*(p^2+R^2*g^2)) :
    HasDerivAt (fun r : ℝ => kinetic κ (config m R+r • U.1.1) (mom κ m R s+r • U.1.2.1) +
      matterDensity e (modelJet κ m R s k a p g+r • U)) (coreWork κ m R s p g U) 0 := by
  let X := config m R
  let P := mom κ m R s
  let H := U.1.1
  let W := U.1.2.1
  have hd : 0 < (q X).det := by rw [det_config]; positivity
  let V := volumeVar X H hd
  let Iv := inverseVar X H hd
  let n := affineN X H
  have V0 : V.value=m*R := (volumeVar_value _ _ _).trans (vol_config _ _ hm hr)
  have vn : V.value≠0 := by rw [V0]; positivity
  let I := reciprocal V vn
  let C := const κ*coreVar X P H W + const (1/2)*matterKineticVar X p U
  let B := matterSpatialVar Iv e a g U
  let T := matterShiftVar X e a p g U
  let F := n*I*C + n*V*B + T
  have curves : F.curve = fun r : ℝ => kinetic κ (config m R+r • U.1.1) (mom κ m R s+r • U.1.2.1) + matterDensity e (modelJet κ m R s k a p g+r • U) := funext fun r => by
    rw [matter_curve κ m R s k e a p g U r hd]
    simp only [F,curve_add,curve_mul,C,curve_const,I,reciprocal,n,affineN_curve,
      V,volumeVar_curve,coreVar_curve,kinetic,X,P,H,W,B,T,Iv]
    ring
  rw [←curves]
  apply F.tangent.congr_deriv
  obtain ⟨_,ck,cs⟩ := kinetic_values κ m R s H W hκ hm.ne' hr.ne'
  obtain ⟨vs,i0⟩ := volume_inverse_slope X H m R hm hr (q_config _ _) hd
  obtain ⟨mk,ms,b0,bs,ts⟩ := matter_values m R e a p g hm hr U Iv
    (inverseVar_value X H hd) i0
  have c0 : C.value = -(R^2*g^2)/2 := by
    simp only [C,value_add,value_mul,value_const,ck,mk,X,P]
    field_simp
    linarith only [con]
  have c1 : C.slope =
      2*s*m^2*q W 0 0+R*(q W 1 1+q W 2 2)-2*s/(κ*m^2)*q H 0 0-
      (s+1/2)/(κ*R)*(q H 1 1+q H 2 2)+p*U.2.1.2.1 := by
    simp only [C,slope_add,slope_mul,value_const,slope_const,cs,ms,zero_mul,zero_add,X,P]
    field_simp
  have ns : n.slope=N H := rfl
  have n0 : n.value=m*R := rfl
  change B.value = _ at b0
  change B.slope = _ at bs
  change T.slope = _ at ts
  change V.slope = _ at vs
  change F.slope = _
  simp only [F,slope_add,slope_mul,value_mul,c0,c1,n0,b0,bs,ts,I,reciprocal,V0,vs,
    ns,H,W,coreWork]
  field_simp
  ring

end EMKG.Full.Geometry.Gowdy
