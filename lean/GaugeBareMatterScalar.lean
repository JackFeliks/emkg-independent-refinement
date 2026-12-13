import GaugeBareMatterCalc
import GaugeCovContract

/-! The gauge rotations cancel in the potential, momentum norm and
charged gradient contraction. No Gauss assumption is used here. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
namespace MatterLie
open Cov
variable {f : Fields} {m : Axis} {s : Scalar} {t : ℝ}

abbrev phase (f : Fields) (m : Axis) (s : Scalar) : Scalar := fun z => s z * f.A m z
abbrev grad (e : ℝ) (f : Fields) (i : Axis) : P := fun z => normalGradient e f z i

theorem phi_pm (e : ℝ) (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x))
    (x : Spatial) :
    pm m s f.φ (t,x) = lieRotation e (phase f m s (t,x)) (f.φ (t,x)) := by
  have E : dt f.φ (t,x) = s (t,x) • dx f.φ m (t,x) +
      lieRotation e (phase f m s (t,x)) (f.φ (t,x)) :=
    congrArg (fun u : CanonicalPoint => u.2.1.2) (h x)
  rw [pm,E,add_sub_cancel_left]

theorem scalar_momentum (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    md m s (fun z => dot (f.p z) (f.p z)) (t,x) =
      2 * dx s m (t,x) * dot (f.p (t,x)) (f.p (t,x)) := by
  have E : dt f.p (t,x) = dx (fun w => s w • f.p w) m (t,x) +
      lieRotation e (phase f m s (t,x)) (f.p (t,x)) :=
    congrArg (fun u : CanonicalPoint => u.2.2.2) (h x)
  rw [md_dot hf.p hf.p,pm,E,lie_dx_smul S.left hf.p]
  simp only [dot,lieRotation,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem scalar_potential (e : ℝ) (hf : RegularFields f)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    md m s (fun z => dot (f.φ z) (f.φ z)) (t,x) = 0 := by
  rw [md_dot hf.φ hf.φ,phi_pm e h]
  simp only [dot,lieRotation]
  ring

theorem gradient_lie (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (i : Axis) (x : Spatial) :
    pm m s (grad e f i) (t,x) =
      dx s i (t,x) • grad e f m (t,x) +
      lieRotation e (phase f m s (t,x)) (grad e f i (t,x)) := by
  have E : dt (f.A i) (t,x) = lieA f m s i (t,x) - dx (phase f m s) i (t,x) :=
    congrArg (fun u : CanonicalPoint => u.2.1.1 i) (h x)
  have A : ContDiff ℝ ∞ (phase f m s) := S.left.mul (hf.A m)
  unfold grad
  rw [grad_pm e hf,pm_dx S.left hf.φ (rot_s e A hf.φ) (phi_pm e h),rot_dx e A hf.φ,
    phi_pm e h,md,E,lieA]
  ext <;> simp only [lieRotation,normalGradient,chargedD,dx,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

abbrev R (e : ℝ) (f : Fields) (i j : Axis) : Scalar := fun z => dot (grad e f i z) (grad e f j z)

theorem grad_s (e : ℝ) (hf : RegularFields f) (i : Axis) :
    ContDiff ℝ ∞ (grad e f i) := scalar_gradient_smooth e hf hf.φ i

theorem R_s (e : ℝ) (hf : RegularFields f) (i j : Axis) :
    ContDiff ℝ ∞ (R e f i j) := dot_s (grad_s e hf i) (grad_s e hf j)

theorem grad_pair (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (i j : Axis) (x : Spatial) :
    md m s (R e f i j) (t,x) = dx s i (t,x) * R e f m j (t,x) +
      dx s j (t,x) * R e f i m (t,x) := by
  unfold R
  rw [md_dot (grad_s e hf i) (grad_s e hf j),gradient_lie e hf S h,gradient_lie e hf S h]
  simp only [dot,lieRotation,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

abbrev gradientNorm (e : ℝ) (f : Fields) : Scalar :=
  fun z => ∑ i, ∑ j, Cov.y f i j z * R e f i j z

theorem gradient_s (e : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (gradientNorm e f) :=
  ContDiff.sum (s:=univ) fun i _ => ContDiff.sum (s:=univ) fun j _ =>
    (ys hf i j).mul (R_s e hf i j)

theorem gradient_md (e : ℝ) (hf : RegularFields f) (S : Test s)
    (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f m s (t,x)) (x : Spatial) :
    md m s (gradientNorm e f) (t,x) = 0 := by
  have A (i j) := (ys hf i j).mul (R_s e hf i j)
  have B (i) := ContDiff.sum (s:=univ) fun j _ => A i j
  unfold gradientNorm
  rw [msum (fun i z => ∑ j, Cov.y f i j z * R e f i j z) B]
  simp only [fun i => msum (fun j z => Cov.y f i j z * R e f i j z) (A i),
    fun i j => mmul (ys hf i j) (R_s e hf i j),inverse hf (metric_from_lie e hf h),
    grad_pair e hf S h]
  exact trace_invariant m (fun i => dx s i (t,x)) (fun i j => Cov.y f i j (t,x))
    (fun i j => R e f i j (t,x))

#print axioms gradient_md
#print axioms scalar_momentum
#print axioms scalar_potential
end MatterLie
end EMKG.Full.Geometry.Charged.Jets.ADM
