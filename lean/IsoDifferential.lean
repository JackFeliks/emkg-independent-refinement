import IsoData

/-! First-order scalar calculus for the homogeneous Hamiltonian. Each
scalar carries its curve, value and certified directional derivative. -/
noncomputable section
namespace EMKG.Full.Geometry
open Physical
open scoped ContDiff

structure ScalarVariation where
  curve : ℝ → ℝ
  value : ℝ
  slope : ℝ
  atZero : curve 0 = value
  tangent : HasDerivAt curve slope 0

namespace ScalarVariation

def const (a : ℝ) : ScalarVariation :=
  ⟨fun _ => a,a,0,rfl,hasDerivAt_const _ _⟩

def affine (a b : ℝ) : ScalarVariation :=
  ⟨fun r => a+r*b,a,b,by simp,by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a⟩

def ofDifferentiable (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) : ScalarVariation :=
  ⟨f,f 0,deriv f 0,rfl,hf.hasDerivAt⟩

instance : Add ScalarVariation where
  add a b := ⟨fun r => a.curve r + b.curve r, a.value+b.value,a.slope+b.slope,
    by rw [a.atZero,b.atZero],a.tangent.fun_add b.tangent⟩

instance : Sub ScalarVariation where
  sub a b := ⟨fun r => a.curve r - b.curve r, a.value-b.value,a.slope-b.slope,
    by rw [a.atZero,b.atZero],a.tangent.fun_sub b.tangent⟩

instance : Mul ScalarVariation where
  mul a b := ⟨fun r => a.curve r * b.curve r, a.value*b.value,a.slope*b.value+a.value*b.slope,
    by rw [a.atZero,b.atZero],by simpa only [a.atZero,b.atZero] using a.tangent.fun_mul b.tangent⟩

def sum (a : Axis → ScalarVariation) : ScalarVariation :=
  ⟨fun r => ∑ i, (a i).curve r, ∑ i, (a i).value, ∑ i, (a i).slope,
    by simp only [fun i => (a i).atZero], HasDerivAt.fun_sum fun i _ => (a i).tangent⟩

@[simp] theorem value_add (a b : ScalarVariation) : (a+b).value = a.value+b.value := rfl
@[simp] theorem value_sub (a b : ScalarVariation) : (a-b).value = a.value-b.value := rfl
@[simp] theorem value_mul (a b : ScalarVariation) : (a*b).value = a.value*b.value := rfl
@[simp] theorem slope_add (a b : ScalarVariation) : (a+b).slope = a.slope+b.slope := rfl
@[simp] theorem slope_sub (a b : ScalarVariation) : (a-b).slope = a.slope-b.slope := rfl
@[simp] theorem slope_mul (a b : ScalarVariation) : (a*b).slope = a.slope*b.value+a.value*b.slope := rfl
@[simp] theorem value_sum (a : Axis → ScalarVariation) : (sum a).value = ∑ i, (a i).value := rfl
@[simp] theorem slope_sum (a : Axis → ScalarVariation) : (sum a).slope = ∑ i, (a i).slope := rfl
@[simp] theorem value_const (a : ℝ) : (const a).value = a := rfl
@[simp] theorem slope_const (a : ℝ) : (const a).slope = 0 := rfl
@[simp] theorem value_affine (a b : ℝ) : (affine a b).value = a := rfl
@[simp] theorem slope_affine (a b : ℝ) : (affine a b).slope = b := rfl
@[simp] theorem curve_add (a b : ScalarVariation) (r : ℝ) : (a+b).curve r = a.curve r+b.curve r := rfl
@[simp] theorem curve_sub (a b : ScalarVariation) (r : ℝ) : (a-b).curve r = a.curve r-b.curve r := rfl
@[simp] theorem curve_mul (a b : ScalarVariation) (r : ℝ) : (a*b).curve r = a.curve r*b.curve r := rfl
@[simp] theorem curve_sum (a : Axis → ScalarVariation) (r : ℝ) : (sum a).curve r = ∑ i, (a i).curve r := rfl
@[simp] theorem curve_const (a r : ℝ) : (const a).curve r = a := rfl
@[simp] theorem curve_affine (a b r : ℝ) : (affine a b).curve r = a+r*b := rfl

end ScalarVariation
end EMKG.Full.Geometry
