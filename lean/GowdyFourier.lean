import GowdyHarmonics
import GowdyDifferential
import LongitudinalCanonical

/-! A finite trigonometric polynomial of arbitrary real positions and
velocities evolves by the linear scalar wave equation. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Real Function Set
open scoped Real ContDiff
set_option maxHeartbeats 1500000

structure FourierData (N : ℕ) where
  cosValue : Fin N → ℝ
  sinValue : Fin N → ℝ
  cosRate : Fin N → ℝ
  sinRate : Fin N → ℝ

namespace FourierData
variable {N : ℕ}
private abbrev Coeff (N : ℕ) := Fin N → ℝ → ℝ
private def foldWave (A B : Coeff N) (z : ℝ × ℝ) :=
  ∑ i : Fin N, (A i z.1*cos ((i.val:ℝ)*z.2) + B i z.1*sin ((i.val:ℝ)*z.2))
private def liftWave (A B : Coeff N) (z : SpaceTime) := foldWave A B (Longitudinal.project z)
private def scale (B : Coeff N) (i : Fin N) (t : ℝ) := (i.val:ℝ)*B i t
private def negScale (A : Coeff N) (i : Fin N) (t : ℝ) := -(i.val:ℝ)*A i t
private theorem fold_smooth {A B : Coeff N} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) : ContDiff ℝ ∞ (foldWave A B) := by
  unfold foldWave
  fun_prop

private theorem time_fold {A B : Coeff N} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    dt (liftWave A B) = liftWave (fun i=>deriv (A i)) (fun i=>deriv (B i)) := by
  funext z
  have E := Longitudinal.timeProjection ((fold_smooth hA hB).differentiable (by simp)) z
  apply E.trans
  apply HasDerivAt.deriv
  change HasDerivAt (fun t => ∑ i : Fin N, (A i t*cos ((i.val:ℝ)*(z.2 0))+B i t*sin ((i.val:ℝ)*(z.2 0))))
    (∑ i : Fin N, (deriv (A i) z.1*cos ((i.val:ℝ)*(z.2 0))+deriv (B i) z.1*sin ((i.val:ℝ)*(z.2 0)))) z.1
  exact HasDerivAt.fun_sum fun i _ =>
    (((hA i).differentiable (by simp) z.1).hasDerivAt.mul_const (cos ((i.val:ℝ)*(z.2 0)))).fun_add
      (((hB i).differentiable (by simp) z.1).hasDerivAt.mul_const (sin ((i.val:ℝ)*(z.2 0))))

private theorem space_fold {A B : Coeff N} (hA : ∀ i, ContDiff ℝ ∞ (A i))
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) :
    dx (liftWave A B) = liftWave (scale B) (negScale A) := by
  funext z
  have E := Longitudinal.spaceProjection ((fold_smooth hA hB).differentiable (by simp)) z 0
  simp only [if_true] at E
  apply E.trans
  apply HasDerivAt.deriv
  unfold foldWave liftWave
  apply HasDerivAt.fun_sum
  intro i _
  have x := (hasDerivAt_id' (z.2 0)).const_mul (i.val:ℝ)
  apply ((x.cos.const_mul (A i z.1)).fun_add (x.sin.const_mul (B i z.1))).congr_deriv
  simp only [scale,negScale,mul_one,Longitudinal.project]
  ring

private theorem cos_nat_period (n : ℕ) : Periodic (fun x : ℝ => cos ((n:ℝ)*x)) (2*π) := by
  intro x
  change cos ((n:ℝ)*(x+2*π)) = _
  rw [mul_add]
  simpa only [nsmul_eq_mul] using (cos_periodic.nsmul n) ((n:ℝ)*x)
private theorem sin_nat_period (n : ℕ) : Periodic (fun x : ℝ => sin ((n:ℝ)*x)) (2*π) := by
  intro x
  change sin ((n:ℝ)*(x+2*π)) = _
  rw [mul_add]
  simpa only [nsmul_eq_mul] using (sin_periodic.nsmul n) ((n:ℝ)*x)

private def cosAmp (d : FourierData N) (i : Fin N) := harmonic i.val (d.cosValue i) (d.cosRate i)
private def sinAmp (d : FourierData N) (i : Fin N) := harmonic i.val (d.sinValue i) (d.sinRate i)
def φ (d : FourierData N) : S := liftWave (fun i => (d.cosAmp i).f) (fun i => (d.sinAmp i).f)
def initialValue (d : FourierData N) (x : ℝ) :=
  ∑ i : Fin N, (d.cosValue i*cos ((i.val:ℝ)*x)+d.sinValue i*sin ((i.val:ℝ)*x))
def initialRate (d : FourierData N) (x : ℝ) :=
  ∑ i : Fin N, (d.cosRate i*cos ((i.val:ℝ)*x)+d.sinRate i*sin ((i.val:ℝ)*x))

variable (d : FourierData N)
theorem smooth : ContDiff ℝ ∞ d.φ :=
  (fold_smooth (fun i => (d.cosAmp i).smooth) (fun i => (d.sinAmp i).smooth)).comp
    (by unfold Longitudinal.project; fun_prop : ContDiff ℝ ∞ Longitudinal.project)

theorem inactive (z : SpaceTime) (i : Axis) (hi : i≠0) : spatialD d.φ z i=0 := by
  unfold φ liftWave
  rw [Longitudinal.spaceProjection ((fold_smooth (fun i => (d.cosAmp i).smooth)
    (fun i => (d.sinAmp i).smooth)).differentiable (by simp)),if_neg hi]

theorem periodic : FieldPeriodic d.φ := by
  intro t x y h
  obtain ⟨k,E⟩ := h 0
  change (∑ i : Fin N, ((d.cosAmp i).f t*cos ((i.val:ℝ)*x 0)+(d.sinAmp i).f t*sin ((i.val:ℝ)*x 0)))=_
  rw [E,←zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hc := ((cos_nat_period i.val).zsmul k) (y 0)
  have hs := ((sin_nat_period i.val).zsmul k) (y 0)
  exact congrArg₂ (·+·) (congrArg ((d.cosAmp i).f t * ·) hc) (congrArg ((d.sinAmp i).f t * ·) hs)

theorem initial (x : Spatial) :
    d.φ (0,x)=d.initialValue (x 0) ∧ dt d.φ (0,x)=d.initialRate (x 0) := by
  dsimp only [φ]
  rw [time_fold (fun i => (d.cosAmp i).smooth) (fun i => (d.sinAmp i).smooth)]
  simp [liftWave,foldWave,Longitudinal.project,initialValue,initialRate,
    fun i => (d.cosAmp i).initial,fun i => (d.sinAmp i).initial,
    fun i => (d.cosAmp i).initialRate,fun i => (d.sinAmp i).initialRate]

theorem wave (z : SpaceTime) : dt (dt d.φ) z = (rad z)^2*dx (dx d.φ) z := by
  let A := fun i => (d.cosAmp i).f
  let B := fun i => (d.sinAmp i).f
  have a : ∀ i, ContDiff ℝ ∞ (A i) := fun i => (d.cosAmp i).smooth
  have b : ∀ i, ContDiff ℝ ∞ (B i) := fun i => (d.sinAmp i).smooth
  change dt (dt (liftWave A B)) z = _*dx (dx (liftWave A B)) z
  rw [time_fold a b,time_fold (fun i => (contDiff_infty_iff_deriv.mp (a i)).2)
    (fun i => (contDiff_infty_iff_deriv.mp (b i)).2),space_fold a b,
    space_fold (A:=scale B) (B:=negScale A) (fun i => contDiff_const.mul (b i)) (fun i => contDiff_const.mul (a i))]
  simp only [liftWave,foldWave,Longitudinal.project,scale,negScale,A,B,
    fun i => (d.cosAmp i).eqn z.1,fun i => (d.sinAmp i).eqn z.1,Finset.mul_sum]
  have fr : frequency z.1=(rad z)^2 := by simp [frequency,rad,two_mul,exp_add,pow_two]
  rw [fr]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Setting both sine coefficient arrays to zero yields reflection-symmetric
data, a convenient sufficient condition for zero integrated scalar momentum. -/
theorem even_of_cosine (value : ∀ i, d.sinValue i=0) (rate : ∀ i, d.sinRate i=0) (x : ℝ) :
    d.initialValue (-x)=d.initialValue x ∧ d.initialRate (-x)=d.initialRate x := by
  simp [initialValue,initialRate,value,rate]

#print axioms initial
#print axioms wave
end FourierData
end EMKG.Full.Geometry.Gowdy
