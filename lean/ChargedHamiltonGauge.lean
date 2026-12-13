import ChargedHamiltonKinetic
import ChargedHamiltonMatter

/-! Primary gauge momenta contribute the time derivative of the lapse.
The shift work vanishes at this charge-neutral background. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Hamilton
open Physical ScalarVariation Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def point (κ m R v w a E f p : ℝ) : CanonicalPoint :=
  ((Gowdy.config m R,momentum κ m R v w),(along a,(f,0)),(along E,(p,0)))

def primary (κ : ℝ) (z : CanonicalPoint) :=
  N z.1.1^2 * lapseQuadratic κ z + N z.1.1^3 * lapseCubic κ z

def drive (κ e : ℝ) (z : CanonicalPoint) :=
  primary κ z + ∑ i, shift z.1.1 i * tangentialConstraint e z i

theorem drive_deriv (κ m R v w a E f p e : ℝ) (U : CanonicalPoint)
    (hk : κ ≠ 0) (hm : 0 < m) (hr : 0 < R) :
    HasDerivAt (fun r : ℝ => drive κ e (point κ m R v w a E f p + r • U))
      (m*R*(v+w)*N U.1.2) 0 := by
  let X := Gowdy.config m R
  let P := momentum κ m R v w
  have hd : 0 < (q X).det := by rw [det_config]; positivity
  let V := volumeVar X U.1.1 hd
  have V0 : V.value=m*R := (volumeVar_value _ _ _).trans (vol_config _ _ hm hr)
  have vn : V.value ≠ 0 := by rw [V0]; positivity
  let I := reciprocal V vn
  let W := inverseVar X U.1.1 hd
  let n := affineN X U.1.1
  let l := affineN P U.1.2
  let b := affineShift P U.1.2
  let Q := const (-κ/2)*I * traceVar X P U.1.1 U.1.2 * l
  let C := const (κ/8)*I*l*l - const (κ/2)*I*(sum fun i => b i * (sum fun j => W i j * b j))
  let T := shiftTerm X e a f p U
  let F := n*n*Q + n*n*n*C + T
  have curves : F.curve = fun r : ℝ => drive κ e (point κ m R v w a E f p + r • U) := by
    funext r
    simp only [drive,primary,lapseQuadratic,lapseCubic,tangentialConstraint,scalarCharge,charge,
      point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,zero_add,F,Q,C,b,n,l,T,shiftTerm,I,reciprocal,W,V,X,P,
      curve_add,curve_sub,curve_mul,curve_sum,curve_const,curve_affine,traceVar_curve,
      affineN_curve,affineShift_curve,volumeVar_curve,inverseVar_curve]
    rw [show (∑ i,shift (Gowdy.config m R+r • U.1.1) i*(e*(along a i + r*U.2.1.1 i))*
        (r*U.2.2.2.2*(f+r*U.2.1.2.1)-(p+r*U.2.2.2.1)*(r*U.2.1.2.2))) =
      ∑ i,shift (Gowdy.config m R+r • U.1.1) i * (e*(along a i + r*U.2.1.1 i)*
        (r*U.2.2.2.2*(f+r*U.2.1.2.1)-(p+r*U.2.2.2.1)*(r*U.2.1.2.2))) from
      Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _]
    ring
  rw [← curves]
  apply F.tangent.congr_deriv
  have tr : (traceVar X P U.1.1 U.1.2).value = -(2*v+2*w)/κ :=
    (kinetic_values κ m R v w U.1.1 U.1.2 hk hm.ne' hr.ne').1
  have ts : T.slope = 0 := shift_slope _ _ _ _ _ _ _
  have ns : n.value = m*R := rfl
  have ls : l.slope = N U.1.2 := rfl
  have lv : l.value = 0 := rfl
  have bv (i) : (b i).value = 0 := congrFun (shift_packInitial _ _ _) i
  change F.slope = _
  simp only [F,Q,C,ts,tr,slope_add,slope_mul,value_mul,slope_sub,value_sub,
    slope_sum,value_sum,ns,ls,lv,bv,zero_mul,mul_zero,zero_add,add_zero,sub_zero,
    Finset.sum_const_zero,I,reciprocal,V0,value_const]
  field_simp

end EMKG.Full.Geometry.Charged.Hamilton
