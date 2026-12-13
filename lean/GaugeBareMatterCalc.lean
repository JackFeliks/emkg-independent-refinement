import GaugeCovVolume
import GaugeLieGauss
import GaugeBareMatter

/-! Material differentiation of the charged two-component scalar. -/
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

abbrev P := SpaceTime → Plane
def pm (m : Axis) (s : Scalar) (u : P) (z : SpaceTime) :=
  dt u z - s z • dx u m z

variable {u v : P}

theorem fstD (U : ContDiff ℝ ∞ u) (z a : SpaceTime) :
    fderiv ℝ (fun w => (u w).1) z a = (fderiv ℝ u z a).1 :=
  (Gowdy.line_derivative U.fst z a).unique (Gowdy.line_derivative U z a).fst

theorem sndD (U : ContDiff ℝ ∞ u) (z a : SpaceTime) :
    fderiv ℝ (fun w => (u w).2) z a = (fderiv ℝ u z a).2 :=
  (Gowdy.line_derivative U.snd z a).unique (Gowdy.line_derivative U z a).snd

theorem fstM (U : ContDiff ℝ ∞ u) (m : Axis) (s : Scalar) (z : SpaceTime) :
    md m s (fun w => (u w).1) z = (pm m s u z).1 := by
  simp only [md,dt,dx,spatialD,fstD U,pm,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]

theorem sndM (U : ContDiff ℝ ∞ u) (m : Axis) (s : Scalar) (z : SpaceTime) :
    md m s (fun w => (u w).2) z = (pm m s u z).2 := by
  simp only [md,dt,dx,spatialD,sndD U,pm,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]

theorem pm_dx (S : ContDiff ℝ ∞ s) (U : ContDiff ℝ ∞ u) (V : ContDiff ℝ ∞ v)
    (h : ∀ x : Spatial, pm m s u (t,x) = v (t,x)) (a : Axis) (x : Spatial) :
    pm m s (dx u a) (t,x) = dx v a (t,x) + dx s a (t,x) • dx u m (t,x) := by
  have E := mddx S U.fst V.fst (t:=t) (m:=m)
    (fun x => (fstM U m s (t,x)).trans (congrArg Prod.fst (h x))) a x
  have F := mddx S U.snd V.snd (t:=t) (m:=m)
    (fun x => (sndM U m s (t,x)).trans (congrArg Prod.snd (h x))) a x
  rw [show dx (fun w => (u w).1) a = fun w => (dx u a w).1 from
    funext fun _ => fstD U _ _] at E
  rw [show dx (fun w => (u w).2) a = fun w => (dx u a w).2 from
    funext fun _ => sndD U _ _] at F
  apply Prod.ext
  · rw [← fstM (smooth_dx U a)]
    simpa only [dx,spatialD,fstD U,fstD V,Prod.fst_add,Prod.smul_fst,smul_eq_mul] using E
  · rw [← sndM (smooth_dx U a)]
    simpa only [dx,spatialD,sndD U,sndD V,Prod.snd_add,Prod.smul_snd,smul_eq_mul] using F

theorem dot_s (U : ContDiff ℝ ∞ u) (V : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun w => dot (u w) (v w)) :=
  (U.fst.mul V.fst).add (U.snd.mul V.snd)

theorem md_dot (U : ContDiff ℝ ∞ u) (V : ContDiff ℝ ∞ v)
    (m : Axis) (s : Scalar) (z : SpaceTime) :
    md m s (fun w => dot (u w) (v w)) z = dot (pm m s u z) (v z) + dot (u z) (pm m s v z) := by
  unfold dot
  rw [madd (U.fst.mul V.fst) (U.snd.mul V.snd), mmul U.fst V.fst,
    mmul U.snd V.snd, fstM U,fstM V,sndM U,sndM V]
  ring

theorem rot_s (e : ℝ) {a : Scalar} (A : ContDiff ℝ ∞ a) (U : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun z => lieRotation e (a z) (u z)) :=
  let B := (contDiff_const (c:=e)).mul A
  (B.neg.mul U.snd).prodMk (B.mul U.fst)

theorem rot_dx (e : ℝ) {a : Scalar} (A : ContDiff ℝ ∞ a) (U : ContDiff ℝ ∞ u)
    (i : Axis) (z : SpaceTime) :
    dx (fun w => lieRotation e (a w) (u w)) i z =
      lieRotation e (dx a i z) (u z) + lieRotation e (a z) (dx u i z) := by
  have F := Gowdy.line_derivative A z (direction i)
  have G := Gowdy.line_derivative U z (direction i)
  have D := (F.const_mul e)
  apply (Gowdy.line_derivative (rot_s e A U) z (direction i)).unique
  apply ((D.neg.fun_mul G.snd).prodMk (D.fun_mul G.fst)).congr_deriv
  ext <;> simp [lieRotation,dx,spatialD]

theorem grad_pm (e : ℝ) (hf : RegularFields f) (j m : Axis) (s : Scalar) (z : SpaceTime) :
    pm m s (fun w => normalGradient e f w j) z = pm m s (dx f.φ j) z +
      lieRotation e (md m s (f.A j) z) (f.φ z) +
      lieRotation e (f.A j z) (pm m s f.φ z) := by
  have U := hf.φ
  have G : ContDiff ℝ ∞ (fun w => normalGradient e f w j) := scalar_gradient_smooth e hf hf.φ j
  have C := (contDiff_const (c:=e)).mul (hf.A j)
  have A : md m s (fun z => e * f.A j z) z = e * md m s (f.A j) z := by
    rw [mmul (contDiff_const (c:=e)) (hf.A j)]
    simp [md,dt,dx,spatialD]
  apply Prod.ext
  · rw [← fstM G]
    change md m s (fun w => (dx f.φ j w).1 - e * f.A j w * (f.φ w).2) z = _
    rw [msub (smooth_dx U j).fst (C.mul U.snd),mmul C U.snd,A,fstM (smooth_dx U j),sndM U]
    simp only [lieRotation,Prod.fst_add]
    ring
  · rw [← sndM G]
    change md m s (fun w => (dx f.φ j w).2 + e * f.A j w * (f.φ w).1) z = _
    rw [madd (smooth_dx U j).snd (C.mul U.fst),mmul C U.fst,A,sndM (smooth_dx U j),fstM U]
    simp only [lieRotation,Prod.snd_add]
    ring

#print axioms grad_pm
#print axioms pm_dx
end MatterLie
end EMKG.Full.Geometry.Charged.Jets.ADM
