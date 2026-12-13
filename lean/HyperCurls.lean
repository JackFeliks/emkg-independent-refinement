import HyperGradient
import HyperCorrection
import GaugeBareMatterCalc
import GaussTime

/-! Compatibility identities for the actual charged variables.
The curl of Dφ has an algebraic curvature term. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {f : Fields}

theorem mixed_derivative {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {u : SpaceTime → U} (hu : ContDiff ℝ ∞ u) (i j : Axis) (z : SpaceTime) :
    dx (dx u j) i z = dx (dx u i) j z := by
  have hd := (contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp) z
  have he (a b : SpaceTime) :
      fderiv ℝ (fun w => fderiv ℝ u w a) z b = fderiv ℝ (fderiv ℝ u) z b a := by
    let L : (SpaceTime →L[ℝ] U) →L[ℝ] U := ContinuousLinearMap.apply ℝ U a
    exact congrArg (fun D : SpaceTime →L[ℝ] U => D b)
      (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  unfold dx spatialD
  rw [he,he]
  exact ((contDiff_infty.mp hu 2).contDiffAt.isSymmSndFDerivAt
    (by norm_num [minSmoothness])).eq _ _

theorem proj_dx {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (e : ℝ) (hf : RegularFields f) (z : SpaceTime) (i : Axis)
    (L : State →L[ℝ] U) :
    L (spatialD (vars e f) z i) = dx (fun w => L (vars e f w)) i z :=
  congrArg (fun D : SpaceTime →L[ℝ] U => D (direction i))
    (L.hasFDerivAt.comp z ((vars_smooth e hf).differentiable (by simp) z).hasFDerivAt).fderiv.symm

def mGrad (e : ℝ) (f : Fields) (z : SpaceTime) (i : Axis) :=
  (fastGradient (vars e f) z i).2

theorem gravity_curl (e : ℝ) (hf : RegularFields f) (z : SpaceTime) (i j : Axis) :
    (fastGradient (vars e f) z i).1.2 j = (fastGradient (vars e f) z j).1.2 i := by
  have H (a b) : (fastGradient (vars e f) z a).1.2 b = dx (dx f.X b) a z :=
    proj_dx e hf z a (bounded {toFun:=fun s => s.2.1.2 b, map_add':=by intros; rfl, map_smul':=by intros; rfl})
  exact (H i j).trans ((mixed_derivative hf.X i j z).trans (H j i).symm)

theorem electric_div (hf : RegularFields f) {z : SpaceTime} (G : continuumGauss e f z = 0) :
    divE (mGrad e f z) = -(e * charge ((vars e f z).2.2.1) ((vars e f z).1.2.1)) := by
  have H (a) : (mGrad e f z a).2.2.1 a = spatialD (f.E a) z a :=
    proj_dx e hf z a (bounded {toFun:=fun s => s.2.2.2.2.1 a, map_add':=by intros; rfl, map_smul':=by intros; rfl})
  unfold divE
  rw [sum_congr rfl fun a _ => H a]
  exact eq_neg_of_add_eq_zero_left G

theorem magnetic_curl (e : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    Closed (mGrad e f z) := by
  have H (a b c) : (mGrad e f z a).2.2.2 b c =
      dx (dx (f.A c) b) a z - dx (dx (f.A b) c) a z := by
    have D : (mGrad e f z a).2.2.2 b c =
        dx (fun w => dx (f.A c) b w - dx (f.A b) c w) a z :=
      proj_dx e hf z a (bounded {toFun:=fun s => s.2.2.2.2.2 b c, map_add':=by intros; rfl, map_smul':=by intros; rfl})
    rw [D]
    exact (Gowdy.line_derivative ((smooth_dx (hf.A c) b).sub (smooth_dx (hf.A b) c))
      z (direction a)).unique ((Gowdy.line_derivative (smooth_dx (hf.A c) b) z (direction a)).fun_sub
        (Gowdy.line_derivative (smooth_dx (hf.A b) c) z (direction a)))
  intro i j k
  rw [H,H,H,mixed_derivative (hf.A j) i k,mixed_derivative (hf.A k) i j,
    mixed_derivative (hf.A i) j k]
  ring

open ADM

def twist (e : ℝ) (s : State) (i j : Axis) :=
  lieRotation e (s.2.2.2.2.2 i j) s.1.2.1 +
  lieRotation e (s.1.2.2 j) (s.2.2.2.1 i) - lieRotation e (s.1.2.2 i) (s.2.2.2.1 j)

theorem scalar_curl (e : ℝ) (hf : RegularFields f) (z : SpaceTime) :
    curlW (mGrad e f z) = twist e (vars e f z) := by
  have H (a b) : (mGrad e f z a).2.1 b =
      dx (dx f.φ b) a z + (lieRotation e (dx (f.A b) a z) (f.φ z) +
        lieRotation e (f.A b z) (dx f.φ a z)) := by
    have D : (mGrad e f z a).2.1 b =
        dx (fun w => dx f.φ b w + lieRotation e (f.A b w) (f.φ w)) a z :=
      proj_dx e hf z a (bounded {toFun:=fun s => s.2.2.2.1 b, map_add':=by intros; rfl, map_smul':=by intros; rfl})
    rw [D,← MatterLie.rot_dx e (hf.A b) hf.φ]
    have U := smooth_dx hf.φ b
    have V := MatterLie.rot_s e (hf.A b) hf.φ
    exact (Gowdy.line_derivative (U.add V) z (direction a)).unique
      ((Gowdy.line_derivative U z (direction a)).fun_add (Gowdy.line_derivative V z (direction a)))
  funext i j
  rw [curlW,H,H,mixed_derivative hf.φ i j]
  ext <;> simp only [twist,vars,Function.comp_apply,observe,fieldJet,low,lieRotation,connection,
    dx,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] <;> ring

#print axioms magnetic_curl
#print axioms scalar_curl
end EMKG.Full.Geometry.Charged.Jets.Hyper
