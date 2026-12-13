import ShearCurvatureVariation

/-! Directional derivatives of the spatial volume and longitudinal inverse
component. All ten canonical configuration coordinates may vary. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Matrix ScalarVariation
open scoped ContDiff
set_option maxHeartbeats 1500000

def affineQ (X H : V) (i j : Axis) := affine (q X i j) (q H i j)

theorem affineQ_curve (X H : V) (r : ℝ) (i j : Axis) :
    (affineQ X H i j).curve r = q (X+r • H) i j := by
  simp [affineQ,q,PiLp.add_apply,PiLp.smul_apply,add_div,mul_div_assoc]

def affineN (X H : V) := affine (N X) (N H)
def affineShift (X H : V) (i : Axis) := affine (shift X i) (shift H i)
@[simp] theorem affineN_curve (X H : V) (r : ℝ) : (affineN X H).curve r=N (X+r • H) := rfl
@[simp] theorem affineShift_curve (X H : V) (i : Axis) (r : ℝ) :
    (affineShift X H i).curve r=shift (X+r • H) i := rfl

def volumeVar (X H : V) (hd : 0 < (q X).det) : ScalarVariation :=
  ofDifferentiable _ ((cd_vol ((contDiff_const.add (contDiff_id.smul contDiff_const) :
    ContDiff ℝ ∞ (fun r : ℝ => X+r • H)).contDiffAt) (by simpa using hd)).differentiableAt (by simp))
def reciprocal (a : ScalarVariation) (h : a.value ≠ 0) : ScalarVariation :=
  ⟨fun r => (a.curve r)⁻¹,a.value⁻¹,-a.slope/a.value^2,by rw [a.atZero],
    by simpa only [a.atZero] using a.tangent.fun_inv (a.atZero ▸ h)⟩
def inverseVar (X H : V) (hd : 0 < (q X).det) (i j : Axis) : ScalarVariation :=
  ofDifferentiable _ ((cd_inv ((contDiff_const.add (contDiff_id.smul contDiff_const) :
    ContDiff ℝ ∞ (fun r : ℝ => X+r • H)).contDiffAt) (by simpa using hd) i j).differentiableAt (by simp))

@[simp] theorem volumeVar_value (X H : V) (hd) : (volumeVar X H hd).value=vol X := by
  simp [volumeVar,ofDifferentiable]
@[simp] theorem inverseVar_value (X H : V) (hd) (i j : Axis) :
    (inverseVar X H hd i j).value=inv X i j := by simp [inverseVar,ofDifferentiable]
@[simp] theorem volumeVar_curve (X H : V) (hd) (r : ℝ) :
    (volumeVar X H hd).curve r=vol (X+r • H) := rfl
@[simp] theorem inverseVar_curve (X H : V) (hd) (i j : Axis) (r : ℝ) :
    (inverseVar X H hd i j).curve r=inv (X+r • H) i j := rfl

private def detVar (V : Axis → Axis → ScalarVariation) :=
  V 0 0*V 1 1*V 2 2 - V 0 0*V 1 2*V 2 1 - V 0 1*V 1 0*V 2 2 +
  V 0 1*V 1 2*V 2 0 + V 0 2*V 1 0*V 2 1 - V 0 2*V 1 1*V 2 0
private theorem det_curve (X H : V) (r : ℝ) :
    (detVar (affineQ X H)).curve r = (q (X+r • H)).det := by
  simp [detVar,affineQ_curve,Matrix.det_fin_three]

theorem volume_inverse_slope (X H : V) (m R : ℝ) (hm : 0 < m) (hR : 0 < R)
    (diag : q X = Matrix.diagonal ![m^2,R,R]) (hd : 0 < (q X).det) :
    (volumeVar X H hd).slope = (m*R)/2*(q H 0 0/m^2 + (q H 1 1+q H 2 2)/R) ∧
    (inverseVar X H hd 0 0).slope= -q H 0 0/m^4 := by
  let D := detVar (affineQ X H)
  have d0 : D.value=m^2*R^2 := by simp [D,detVar,affineQ,diag]; ring
  have ds : D.slope=q H 0 0*R^2 + m^2*R*(q H 1 1+q H 2 2) := by
    simp [D,detVar,affineQ,diag]; ring
  have dval : D.curve 0=m^2*R^2 := D.atZero.trans d0
  have dn : D.curve 0≠0 := by rw [dval]; positivity
  have vv : Real.sqrt (D.curve 0) = m*R := by
    rw [dval,←mul_pow,Real.sqrt_sq (mul_pos hm hR).le]
  constructor
  · have Ht : HasDerivAt (volumeVar X H hd).curve (D.slope/(2*Real.sqrt (D.curve 0))) 0 := by
      convert D.tangent.sqrt dn using 1
      funext r
      change vol (X+r • H) = Real.sqrt (D.curve r)
      rw [show D.curve r = (q (X+r • H)).det from det_curve X H r]
      rfl
    rw [(volumeVar X H hd).tangent.unique Ht,vv,ds]
    field_simp
  · let Q := affineQ X H
    let C := Q 1 1*Q 2 2-Q 1 2*Q 2 1
    have hc : C.curve 0=R^2 := by rw [C.atZero]; simp [C,Q,affineQ,diag]; ring
    have cs : C.slope=R*(q H 1 1+q H 2 2) := by simp [C,Q,affineQ,diag]; ring
    have id (r : ℝ) : inv (X+r • H) 0 0 = C.curve r / D.curve r := by
      simp only [C,Q,curve_sub,curve_mul,affineQ_curve,D,det_curve,Physical.inv,Matrix.inv_def,
        Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_three]
      change (q (X+r • H)).det⁻¹ * (_-_) = _
      ring
    have Ht : HasDerivAt (inverseVar X H hd 0 0).curve
        ((C.slope*D.curve 0-C.curve 0*D.slope)/(D.curve 0)^2) 0 := by
      rw [show (inverseVar X H hd 0 0).curve = fun r => C.curve r/D.curve r from funext id]
      exact C.tangent.div D.tangent dn
    rw [(inverseVar X H hd 0 0).tangent.unique Ht,hc,cs,ds,dval]
    field_simp
    ring

end EMKG.Full.Geometry.Gowdy
