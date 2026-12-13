import GowdyMode
import GowdyBase
import LongitudinalCanonical

/-! A spatial cosine mode and its back-reacted metric profile, generated
from two arbitrary scalar Cauchy values and one homogeneous metric constant. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Set Function Real Physical
open scoped Matrix ContDiff Real
set_option maxHeartbeats 1500000

private def product (f h : ℝ → ℝ) (z : SpaceTime) : ℝ := f z.1 * h (z.2 0)

private theorem timeProduct {f h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    dt (product f h) = product (deriv f) h := by
  funext z
  have E := Longitudinal.timeProjection (((hf.comp contDiff_fst).mul (hh.comp contDiff_snd)).differentiable (by simp)) z
  have T := ((hf.differentiable (by simp) z.1).hasDerivAt.mul_const (h (z.2 0))).deriv
  exact E.trans T

private theorem spaceProduct {f h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) :
    dx (product f h) = product f (deriv h) := by
  funext z
  have E := Longitudinal.spaceProjection (((hf.comp contDiff_fst).mul (hh.comp contDiff_snd)).differentiable (by simp)) z 0
  simp only [if_true] at E
  exact E.trans (((hh.differentiable (by simp) (z.2 0)).hasDerivAt.const_mul (f z.1)).deriv)

private theorem periodicProfile {H : ℝ × ℝ → ℝ} (p : ∀ t, Periodic (fun x => H (t,x)) (2*π)) :
    FieldPeriodic (fun z => H (Longitudinal.project z)) := by
  intro t x y h
  obtain ⟨n,hn⟩ := h 0
  change H (t,x 0) = H (t,y 0)
  rw [hn,← zsmul_eq_mul]
  exact ((p t).zsmul n) (y 0)

private theorem noTransverse {H : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ H) (z : SpaceTime) (i : Axis) (hi : i≠0) :
    spatialD (fun z => H (Longitudinal.project z)) z i = 0 := by
  rw [Longitudinal.spaceProjection (h.differentiable (by simp)),if_neg hi]

namespace Mode
variable {f₀ f₁ : ℝ} (d : Mode f₀ f₁)

def meanSource (κ : ℝ) (t : ℝ) := -1/4 + κ*frequency t*(d.f t)^2/4
def mean (κ U₀ : ℝ) (t : ℝ) := U₀ + primitive (d.meanSource κ) t
def phiMode : S := product d.f cos
def metricMode (κ U₀ : ℝ) (z : SpaceTime) :=
  d.mean κ U₀ z.1 + (κ/4)*d.f z.1*deriv d.f z.1*(cos (z.2 0))^2

private theorem smooth_rate : ContDiff ℝ ∞ (deriv d.f) := (contDiff_infty_iff_deriv.mp d.smooth).2
private theorem smoothSource (κ : ℝ) : ContDiff ℝ ∞ (d.meanSource κ) := by
  unfold meanSource frequency
  have := d.smooth
  fun_prop
theorem mean_derivative (κ U₀ t : ℝ) : HasDerivAt (d.mean κ U₀) (d.meanSource κ t) t :=
  (primitive_rate (d.smoothSource κ).continuous t).const_add U₀
theorem mean_smooth (κ U₀ : ℝ) : ContDiff ℝ ∞ (d.mean κ U₀) :=
  contDiff_const.add (primitive_smooth (d.smoothSource κ))

theorem phi_time : dt d.phiMode = product (deriv d.f) cos := timeProduct d.smooth contDiff_cos
theorem phi_space : dx d.phiMode = product d.f (fun x => -sin x) := by
  rw [phiMode,spaceProduct d.smooth contDiff_cos]
  exact congrArg (product d.f) (funext fun _ => Real.deriv_cos)

private theorem smooth2 (κ U₀ : ℝ) : ContDiff ℝ ∞ (fun w : ℝ × ℝ =>
    d.mean κ U₀ w.1 + (κ/4)*d.f w.1*deriv d.f w.1*(cos w.2)^2) := by
  have f := d.smooth
  have v := d.smooth_rate
  have u := d.mean_smooth κ U₀
  fun_prop

theorem metric_time (κ U₀ : ℝ) (z : SpaceTime) :
    dt (d.metricMode κ U₀) z = d.meanSource κ z.1 +
      (κ/4)*((deriv d.f z.1)^2 + d.f z.1*deriv (deriv d.f) z.1)*(cos (z.2 0))^2 := by
  have E := Longitudinal.timeProjection ((d.smooth2 κ U₀).differentiable (by simp)) z
  have h := (d.mean_derivative κ U₀ z.1).fun_add
    (((((d.smooth.differentiable (by simp) z.1).hasDerivAt.const_mul (κ/4)).fun_mul
      ((d.smooth_rate.differentiable (by simp) z.1).hasDerivAt)).mul_const ((cos (z.2 0))^2)))
  exact E.trans (h.deriv.trans (by ring))

theorem metric_space (κ U₀ : ℝ) (z : SpaceTime) : dx (d.metricMode κ U₀) z =
    (κ/4)*d.f z.1*deriv d.f z.1*(2*cos (z.2 0)*(-sin (z.2 0))) := by
  have E := Longitudinal.spaceProjection ((d.smooth2 κ U₀).differentiable (by simp)) z 0
  simp only [if_true] at E
  have h := ((((Real.hasDerivAt_cos (z.2 0)).pow 2).const_mul ((κ/4)*d.f z.1*deriv d.f z.1)).const_add (d.mean κ U₀ z.1))
  exact E.trans (h.deriv.trans (by norm_num))

private theorem radSq (z : SpaceTime) : (rad z)^2 = frequency z.1 := by
  simp only [rad,frequency,two_mul,exp_add,pow_two]

def profile (κ U₀ : ℝ) : Profile κ where
  u := d.metricMode κ U₀
  φ := d.phiMode
  smoothU := (d.smooth2 κ U₀).comp (by unfold Longitudinal.project; fun_prop : ContDiff ℝ ∞ Longitudinal.project)
  smoothPhi := ((d.smooth.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd)).comp
    (by unfold Longitudinal.project; fun_prop : ContDiff ℝ ∞ Longitudinal.project)
  periodicU := periodicProfile (H := fun w => d.mean κ U₀ w.1 +
    (κ/4)*d.f w.1*deriv d.f w.1*(cos w.2)^2) (fun t x => by simp [cos_add_two_pi])
  periodicPhi := periodicProfile (H := fun w => d.f w.1*cos w.2) (fun t x => by simp [cos_add_two_pi])
  inactiveU := noTransverse (d.smooth2 κ U₀)
  inactivePhi := noTransverse ((d.smooth.comp contDiff_fst).mul (contDiff_cos.comp contDiff_snd))
  timeU z := by
    rw [d.metric_time,d.phi_time,d.phi_space,radSq,d.eqn]
    simp only [product,meanSource]
    linear_combination (norm := ring) -(κ*frequency z.1*(d.f z.1)^2/4)*(sin_sq_add_cos_sq (z.2 0))
  spaceU z := by
    rw [d.metric_space,d.phi_time,d.phi_space]
    simp only [product]
    ring
  wave z := by
    rw [d.phi_time,d.phi_space,timeProduct d.smooth_rate contDiff_cos,spaceProduct d.smooth contDiff_sin.neg,radSq]
    have h : deriv (fun s => -sin s) (z.2 0) = -cos (z.2 0) := (Real.hasDerivAt_sin _).neg.deriv
    simp only [product,d.eqn,h]
    ring

end Mode

def modeProfile (κ f₀ f₁ U₀ : ℝ) : Profile κ := (mode f₀ f₁).profile κ U₀

theorem modeProfile_initial (κ f₀ f₁ U₀ : ℝ) (x : Spatial) :
    let d := modeProfile κ f₀ f₁ U₀
    d.φ (0,x) = f₀*cos (x 0) ∧ dt d.φ (0,x) = f₁*cos (x 0) ∧
      d.u (0,x) = U₀+(κ/4)*f₀*f₁*(cos (x 0))^2 := by
  intro d
  let f := mode f₀ f₁
  change f.phiMode (0,x) = _ ∧ dt f.phiMode (0,x) = _ ∧ f.metricMode κ U₀ (0,x) = _
  rw [f.phi_time]
  simp [Mode.phiMode,Mode.metricMode,Mode.mean,primitive,product,f.initial,f.initialRate]

#print axioms modeProfile
#print axioms modeProfile_initial
end EMKG.Full.Geometry.Gowdy
