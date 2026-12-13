import ChargedGauge

/-! Covariant derivatives and curvature under a smooth static gauge. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.StaticGauge
open Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
variable (g : StaticGauge)
set_option maxHeartbeats 1400000

theorem turn_deriv (e : ℝ) {b : SpaceTime → Plane} (hb : ContDiff ℝ ∞ b) (z d : SpaceTime) :
    fderiv ℝ (g.turn e b) z d =
    rotate (e * g.χ z) (chargedD e (fderiv ℝ g.χ z d) (b z) (fderiv ℝ b z d)) := by
  have H := (Gowdy.line_derivative g.smooth z d).const_mul e
  have B := Gowdy.line_derivative hb z d
  have X := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 B
  have Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 B
  have T := ((H.cos.fun_mul X).fun_sub (H.sin.fun_mul Y)).prodMk
    ((H.sin.fun_mul X).fun_add (H.cos.fun_mul Y))
  have J := (Gowdy.line_derivative (g.smooth_turn e hb) z d).unique T
  rw [J]
  ext <;> simp [rotate,chargedD] <;> ring

theorem charged_covariant (e : ℝ) {b : Fields} (h : ContDiff ℝ ∞ b.φ) (z : SpaceTime) (i : Axis) :
    chargedD e ((g.act e b).A i z) ((g.act e b).φ z) (spatialD (g.act e b).φ z i) =
    rotate (e*g.χ z) (chargedD e (b.A i z) (b.φ z) (spatialD b.φ z i)) := by
  simp only [act,Pi.sub_apply,grad,spatialD,g.turn_deriv e h]
  ext <;> simp only [turn,rotate,chargedD] <;> ring

theorem curl_invariant (e : ℝ) {b : Fields} (h : ∀ i, ContDiff ℝ ∞ (b.A i)) (z : SpaceTime)
    (i j : Axis) :
    spatialD ((g.act e b).A j) z i - spatialD ((g.act e b).A i) z j =
    spatialD (b.A j) z i - spatialD (b.A i) z j := by
  have diff (k : Axis) : fderiv ℝ ((g.act e b).A k) z =
      fderiv ℝ (b.A k) z - fderiv ℝ (g.grad k) z :=
    (((h k).differentiable (by simp) z).hasFDerivAt.sub
      ((g.smooth_grad k).differentiable (by simp) z).hasFDerivAt).fderiv
  simp only [spatialD,diff,sub_apply]
  change _ - fderiv ℝ (fun y => fderiv ℝ g.χ y (direction j)) z (direction i) -
    (_ - fderiv ℝ (fun y => fderiv ℝ g.χ y (direction i)) z (direction j)) = _
  rw [directional_derivatives_commute g.smooth z (direction j) (direction i)]
  ring

theorem density_invariant (κ e μ : ℝ) {b : Fields} (hp : ContDiff ℝ ∞ b.φ)
    (ha : ∀ i, ContDiff ℝ ∞ (b.A i)) (z : SpaceTime) :
    continuumDensity κ e μ (fieldJet (g.act e b) z) = continuumDensity κ e μ (fieldJet b z) := by
  simp only [continuumDensity,fieldJet,g.charged_covariant e hp,g.curl_invariant e ha]
  simp only [act,turn,rotateDot]

theorem gauss_invariant (e : ℝ) (b : Fields) (z : SpaceTime) :
    continuumGauss e (g.act e b) z = continuumGauss e b z := by
  have Q (x y : Plane) (θ : ℝ) : charge (rotate θ x) (rotate θ y) = charge x y := by
    calc
      _ = (Real.sin θ^2 + Real.cos θ^2) * charge x y := by simp only [rotate,charge]; ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]
  simp only [continuumGauss,act,turn,Q]

end EMKG.Full.Geometry.Charged.StaticGauge
