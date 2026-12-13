import ChargedHamiltonGauge

/-! Differentiation of the normal constraint multiplied by the lapse.
The lapse test cancels by the original energy constraint. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Hamilton
open Physical ScalarVariation Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def normalWork (κ m R v w a E f p e μ : ℝ) (U : CanonicalPoint) :=
  let H := U.1.1
  let W := U.1.2
  2*v*m^2*q W 0 0 + w*R*(q W 1 1+q W 2 2) +
  (-2*v*w/(κ*m^2)+(E^2+μ^2*R^2*f^2)/2)*q H 0 0 +
  (-w*(v+w/2)/(κ*R) + R*(e^2*a^2+μ^2*m^2)*f^2/2)*(q H 1 1+q H 2 2) +
  m^2*E*U.2.2.1 0 + e^2*R^2*a*f^2*U.2.1.1 0 +
  p*U.2.2.2.1 + R^2*(e^2*a^2+μ^2*m^2)*f*U.2.1.2.1

def normal (κ e μ : ℝ) (z : CanonicalPoint) := N z.1.1 * homogeneousNormalConstraint κ e μ z

theorem normal_deriv (κ m R v w a E f p e μ : ℝ) (U : CanonicalPoint)
    (hk : κ ≠ 0) (hm : 0 < m) (hr : 0 < R)
    (con : 2*v*w+w^2/2-κ/2*(p^2+m^2*E^2+e^2*R^2*a^2*f^2+μ^2*m^2*R^2*f^2)=0) :
    HasDerivAt (fun r : ℝ => normal κ e μ (point κ m R v w a E f p + r • U))
      (normalWork κ m R v w a E f p e μ U) 0 := by
  let X := Gowdy.config m R
  let P := momentum κ m R v w
  let H := U.1.1
  let W := U.1.2
  have hd : 0 < (q X).det := by rw [det_config]; positivity
  let V := volumeVar X H hd
  let Iv := inverseVar X H hd
  let n := affineN X H
  have V0 : V.value=m*R := (volumeVar_value _ _ _).trans (vol_config _ _ hm hr)
  have vn : V.value≠0 := by rw [V0]; positivity
  let I := reciprocal V vn
  let C := const κ*coreVar X P H W + const (1/2)*material X E p U
  let B := potentialTerm Iv e μ a f U
  let F := n*I*C + n*V*B
  have curves : F.curve = fun r : ℝ => normal κ e μ (point κ m R v w a E f p + r • U) := by
    funext r
    simp only [normal,homogeneousNormalConstraint,charged_square]
    simp only [point,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_add,dot,
      F,n,I,C,V,B,Iv,X,H,W,P,reciprocal,material,normVar,potentialTerm,sqPair,
      curve_add,curve_mul,curve_sum,curve_affine,curve_const,affineN_curve,volumeVar_curve,
      inverseVar_curve,affineQ_curve,coreVar_curve]
    ring
  rw [← curves]
  apply F.tangent.congr_deriv
  obtain ⟨_,ck,cs⟩ := kinetic_values κ m R v w H W hk hm.ne' hr.ne'
  obtain ⟨vs,i0⟩ := volume_inverse_slope X H m R hm hr (q_config _ _) hd
  obtain ⟨mk,ms⟩ := material_values m R E p U
  obtain ⟨b0,bs⟩ := potential_values m R e μ a f hm hr U Iv (inverseVar_value X H hd) i0
  have c0 : C.value = -(e^2*R^2*a^2*f^2+μ^2*m^2*R^2*f^2)/2 := by
    simp only [C,value_add,value_mul,value_const,ck,mk,X,P]
    field_simp
    linarith only [con]
  have c1 : C.slope =
      2*v*m^2*q W 0 0+w*R*(q W 1 1+q W 2 2)-2*v*w/(κ*m^2)*q H 0 0-
      w*(v+w/2)/(κ*R)*(q H 1 1+q H 2 2)+q H 0 0*E^2/2+m^2*E*U.2.2.1 0+p*U.2.2.2.1 := by
    simp only [C,slope_add,slope_mul,value_const,slope_const,cs,ms,zero_mul,zero_add,X,P]
    unfold H
    field_simp
    ring
  have ns : n.slope=N H := rfl
  have n0 : n.value=m*R := rfl
  change B.value = _ at b0
  change B.slope = _ at bs
  change V.slope = _ at vs
  change F.slope = _
  simp only [F,slope_add,slope_mul,value_mul,c0,c1,n0,b0,bs,I,reciprocal,V0,vs,
    ns,H,W,normalWork]
  field_simp
  ring

end EMKG.Full.Geometry.Charged.Hamilton
