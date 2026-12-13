import GaugeLieLift
import GaugeCovCalc

/-! The pure cotangent lift transports Gauss as a density. Consequently
its pairing with any spatial gauge rotation vanishes on a Gauss slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {f : Fields} {r s : Scalar}

theorem lie_dx_smul {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : SpaceTime → W} (S : ContDiff ℝ ∞ s) (U : ContDiff ℝ ∞ u) (i : Axis) (z : SpaceTime) :
    dx (fun w => s w • u w) i z = dx s i z • u z + s z • dx u i z := by
  apply (Gowdy.line_derivative (S.smul U) z (direction i)).unique
  apply ((Gowdy.line_derivative S z (direction i)).smul
    (Gowdy.line_derivative U z (direction i))).congr_deriv
  simp only [dx,spatialD,zero_smul,add_zero]
  abel

private theorem Dx_sub {a b : Scalar} (A : ContDiff ℝ ∞ a) (B : ContDiff ℝ ∞ b)
    (i : Axis) (z : SpaceTime) :
    dx (fun w => a w-b w) i z = dx a i z - dx b i z :=
  (Gowdy.line_derivative (A.sub B) z (direction i)).unique
    ((Gowdy.line_derivative A z (direction i)).fun_sub
      (Gowdy.line_derivative B z (direction i)))

private theorem E_transport (hf : RegularFields f) (i : Axis) (S : Test s) (z : SpaceTime) :
    (∑ j, dx (lieE f i s j) j z) =
      dx (fun w => s w * ∑ j, dx (f.E j) j w) i z := by
  let a (j) (w) := dx s j w*f.E j w
  let b (w) := ∑ j, a j w
  have A (j) : ContDiff ℝ ∞ (a j) := (smooth_dx S.left j).mul (hf.E j)
  have B : ContDiff ℝ ∞ b := ContDiff.sum (s:=Finset.univ) fun j _ => A j
  have D (j) := smooth_dx (S.left.mul (hf.E j)) i
  have L (j) : dx (lieE f i s j) j z =
      dx (dx (fun w => s w*f.E j w) j) i z - (if j=i then dx b i z else 0) := by
    unfold lieE
    by_cases h : j=i
    · subst j
      simp only [if_true]
      exact Dx_sub (D i) B i z
    · simp only [if_neg h,sub_zero]
      exact congrFun (Cov.comm (S.left.mul (hf.E j)) i j) z
  have U (j) := smooth_dx (S.left.mul (hf.E j)) j
  have X : (fun w => ∑ j, dx (fun y => s y*f.E j y) j w) =
      fun w => b w + s w * ∑ j, dx (f.E j) j w := by
    funext w
    simp only [fun j => product_dx S.left (hf.E j) j w,Finset.sum_add_distrib,
      ← Finset.mul_sum,b,a]
  have V := S.left.mul (ContDiff.sum (s:=Finset.univ) fun j _ => smooth_dx (hf.E j) j)
  simp only [L,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Cov.xsum _ U,X,sum_dx B V,add_sub_cancel_left]

private theorem charge_transport (hf : RegularFields f) (i : Axis) (S : Test s) (z : SpaceTime) :
    charge (lieScalarP f i s z) (f.φ z) + charge (f.p z) (liePhi f i s z) =
      dx (fun w => s w*charge (f.p w) (f.φ w)) i z := by
  have C : ContDiff ℝ ∞ (fun w => charge (f.p w) (f.φ w)) :=
    (hf.p.snd.mul hf.φ.fst).sub (hf.p.fst.mul hf.φ.snd)
  have P₁ : HasDerivAt (fun r : ℝ => (f.p (z+r • direction i)).1) (dx f.p i z).1 0 :=
    (Gowdy.line_derivative hf.p z (direction i)).fst
  have P₂ : HasDerivAt (fun r : ℝ => (f.p (z+r • direction i)).2) (dx f.p i z).2 0 :=
    (Gowdy.line_derivative hf.p z (direction i)).snd
  have F := Gowdy.line_derivative hf.φ z (direction i)
  have D : lieScalarP f i s z = dx s i z • f.p z + s z • dx f.p i z :=
    lie_dx_smul S.left hf.p i z
  rw [D]
  symm
  apply (Gowdy.line_derivative (S.left.mul C) z (direction i)).unique
  apply ((Gowdy.line_derivative S.left z (direction i)).fun_mul
    ((P₂.fun_mul F.fst).fun_sub (P₁.fun_mul F.snd))).congr_deriv
  simp only [zero_smul,add_zero,charge,liePhi,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,dx,spatialD]
  ring

theorem lie_gauss_transport (e : ℝ) (hf : RegularFields f) (i : Axis) (S : Test s)
    (z : SpaceTime) :
    lieGaussRate e f (lieLift f i s) z = dx (fun w => s w*continuumGauss e f w) i z := by
  have C : ContDiff ℝ ∞ (fun w => charge (f.p w) (f.φ w)) :=
    (hf.p.snd.mul hf.φ.fst).sub (hf.p.fst.mul hf.φ.snd)
  have V := S.left.mul (ContDiff.sum (s:=Finset.univ) fun j _ => smooth_dx (hf.E j) j)
  have Y : (fun w => s w*continuumGauss e f w) =
      fun w => s w*(∑ j, dx (f.E j) j w) + e*(s w*charge (f.p w) (f.φ w)) := by
    funext w
    rw [continuumGauss,show (∑ j, dx (f.E j) j w) = ∑ j, spatialD (f.E j) w j from rfl]
    ring
  simp only [Y,lieGaussRate,lieLift,E_transport hf i S,charge_transport hf i S,
    sum_dx V ((contDiff_const (c:=e)).mul (S.left.mul C)),
    product_dx (contDiff_const (c:=e)) (S.left.mul C),show dx (fun _ => e) i z = 0 by
      simp [dx,spatialD],zero_mul,zero_add]

theorem lie_gauss_zero (e : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (i j : Axis) (S : Test s) (R : Test r) (t : ℝ)
    (G : ∀ x, continuumGauss e f (t,x)=0) :
    spatialIntegral (lieGaugePair e f (lieLift f j r) (fun w => s w*f.A i w)) t = 0 := by
  let u := lieLift f j r
  have hu := lieLift_smooth hf j R
  have pu : PeriodicFields u := lieLift_fields hf hp j R
  have Y (a) : ContDiff ℝ ∞ (lieGaugeBoundary f u i s a) :=
    (S.left.mul (hf.A i)).mul (contDiff_pi.mp hu.snd.snd.fst a)
  have Z (a) : FieldPeriodic (lieGaugeBoundary f u i s a) := by
    intro b x y h
    simp only [lieGaugeBoundary,S.periodic trivial b x y h,hp.A i b x y h,pu.E a b x y h]
  have D (x : Spatial) : lieGaussRate e f u (t,x) = 0 := by
    rw [show u = lieLift f j r from rfl,lie_gauss_transport e hf j R]
    have K (x : Spatial) : r (t,x)*continuumGauss e f (t,x) = 0 := by rw [G,mul_zero]
    rw [dx,spatial_trace (R.left.mul (continuumGauss_smooth e hf)) (contDiff_const (c:=(0:ℝ))) K]
    simp [spatialD]
  have J (x : Spatial) : lieGaugePair e f u (fun w => s w*f.A i w) (t,x) =
      -(∑ a,spatialD (lieGaugeBoundary f u i s a) (t,x) a) := by
    have H := lie_gauss_parts e hf i S.left hu (t,x)
    change lieCorrectionRate e f u i s (t,x) = _ at H
    simp only [lieCorrectionRate,D,G,mul_zero,add_zero] at H
    exact eq_neg_of_add_eq_zero_left H.symm
  have H := spatialIntegral_divergence _ Y Z t
  change spatialIntegral (lieGaugePair e f u _) t = 0
  unfold spatialIntegral at H ⊢
  simp only [J,MeasureTheory.integral_neg,H,neg_zero]

#print axioms lie_gauss_zero
end EMKG.Full.Geometry.Charged.Jets.ADM
