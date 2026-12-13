import ConstraintClosure
import ConstraintPrimary

/-! Initial variations of smooth scalar fields with zero trace at time zero.
The extension representing a first variation enters only by its spatial trace. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace RicciCalc
structure Variation (f v : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ f
  regular : ContDiff ℝ ∞ v
  zero : ∀ x : Spatial, f (0,x) = 0
  rate : ∀ x : Spatial, dt f (0,x) = v (0,x)

variable {f g v w : Scalar}

theorem derivative_const (c : ℝ) (z : SpaceTime) (i : Axis) :
    dx (fun _ => c) i z = 0 := by simp [dx,spatialD]

theorem derivative_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Axis) (z : SpaceTime) :
    dx (fun t => f t + g t) i z = dx f i z + dx g i z :=
  (Gowdy.line_derivative (hf.add hg) z (direction i)).unique
    ((Gowdy.line_derivative hf z (direction i)).fun_add (Gowdy.line_derivative hg z (direction i)))

theorem derivative_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Axis) (z : SpaceTime) :
    dx (fun t => f t - g t) i z = dx f i z - dx g i z :=
  (Gowdy.line_derivative (hf.sub hg) z (direction i)).unique
    ((Gowdy.line_derivative hf z (direction i)).fun_sub (Gowdy.line_derivative hg z (direction i)))

theorem derivative_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Axis) (z : SpaceTime) :
    dx (fun t => c * f t) i z = c * dx f i z :=
  (Gowdy.line_derivative (contDiff_const.mul hf) z (direction i)).unique
    ((Gowdy.line_derivative hf z (direction i)).const_mul c)

theorem spatial_variation (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    {c : ℝ} (start : ∀ x : Spatial, f (0,x)=c)
    (rate : ∀ x : Spatial, dt f (0,x)=v (0,x)) (i : Axis) :
    Variation (dx f i) (dx v i) := by
  refine ⟨smooth_dx hf i,smooth_dx hv i,?_,?_⟩
  · intro x
    exact (spatial_trace hf (contDiff_const (c:=c)) start x i).trans (derivative_const c _ _)
  · intro x
    rw [dt_dx hf]
    exact spatial_trace (smooth_dt hf) hv rate x i

namespace Variation

theorem spatial (h : Variation f v) (i : Axis) : Variation (dx f i) (dx v i) :=
  spatial_variation h.smooth h.regular h.zero h.rate i

theorem add (h : Variation f v) (k : Variation g w) :
    Variation (fun z => f z+g z) (fun z => v z+w z) := by
  refine ⟨h.smooth.add k.smooth,h.regular.add k.regular,fun x => by rw [h.zero,k.zero,add_zero],?_⟩
  intro x
  apply (Gowdy.line_derivative (h.smooth.add k.smooth) (0,x) timeAxis).unique
  exact ((Gowdy.line_derivative h.smooth (0,x) timeAxis).fun_add
    (Gowdy.line_derivative k.smooth (0,x) timeAxis)).congr_deriv
    (congrArg₂ (· + ·) (h.rate x) (k.rate x))

theorem sub (h : Variation f v) (k : Variation g w) :
    Variation (fun z => f z-g z) (fun z => v z-w z) := by
  refine ⟨h.smooth.sub k.smooth,h.regular.sub k.regular,fun x => by rw [h.zero,k.zero,sub_zero],?_⟩
  intro x
  apply (Gowdy.line_derivative (h.smooth.sub k.smooth) (0,x) timeAxis).unique
  exact ((Gowdy.line_derivative h.smooth (0,x) timeAxis).fun_sub
    (Gowdy.line_derivative k.smooth (0,x) timeAxis)).congr_deriv
    (congrArg₂ (· - ·) (h.rate x) (k.rate x))

theorem mul_left (h : Variation f v) (hg : ContDiff ℝ ∞ g)
    {c : ℝ} (e : ∀ x : Spatial, g (0,x)=c) :
    Variation (fun z => g z*f z) (fun z => c*v z) := by
  refine ⟨hg.mul h.smooth,contDiff_const.mul h.regular,fun x => by rw [h.zero,mul_zero],?_⟩
  intro x
  apply (Gowdy.line_derivative (hg.mul h.smooth) (0,x) timeAxis).unique
  apply ((Gowdy.line_derivative hg (0,x) timeAxis).fun_mul
    (Gowdy.line_derivative h.smooth (0,x) timeAxis)).congr_deriv
  simp only [zero_smul,add_zero,h.zero,mul_zero,zero_add,e]
  exact congrArg (c * ·) (h.rate x)

theorem product (h : Variation f v) (k : Variation g w) : Variation (fun z => f z*g z) 0 := by
  have P := k.mul_left h.smooth h.zero
  simp only [zero_mul] at P
  exact P

theorem half (h : Variation f v) : Variation (fun z => f z/2) (fun z => v z/2) := by
  refine ⟨h.smooth.div_const 2,h.regular.div_const 2,fun x => by rw [h.zero,zero_div],?_⟩
  intro x
  apply (Gowdy.line_derivative (h.smooth.div_const 2) (0,x) timeAxis).unique
  exact ((Gowdy.line_derivative h.smooth (0,x) timeAxis).div_const 2).congr_deriv
    (congrArg (· / 2) (h.rate x))

theorem sum {F V : Axis → Scalar} (h : ∀ i, Variation (F i) (V i)) :
    Variation (fun z => ∑ i, F i z) (fun z => ∑ i, V i z) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem change_rate (h : Variation f v) (e : ∀ z, v z = w z) : Variation f w :=
  (funext e : v = w) ▸ h

end Variation
end RicciCalc
end EMKG.Full.Geometry.Charged.Jets.ADM
