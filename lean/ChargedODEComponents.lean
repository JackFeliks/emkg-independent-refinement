import ChargedBase

/-! First-order equations extracted from the eight-component flow. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open scoped ContDiff

private theorem leftD {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {z : ℝ → A × B} {d : A × B} {t : ℝ}
    (h : HasDerivAt z d t) : HasDerivAt (fun r => (z r).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt t h

private theorem rightD {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {z : ℝ → A × B} {d : A × B} {t : ℝ}
    (h : HasDerivAt z d t) : HasDerivAt (fun r => (z r).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt t h

namespace Sol
variable {κ e μ : ℝ} {c : ℝ → State} {t : ℝ} (h : Sol κ e μ c t)
include h

theorem du : HasDerivAt (fun r => u (c r)) (v (c t)) t := leftD (leftD h)
theorem dy : HasDerivAt (fun r => y (c r)) (w (c t)) t := rightD (leftD h)
theorem dv : HasDerivAt (fun r => v (c r))
    (κ/2*interaction e (c t) + κ/4*(mass μ (c t) - electric (c t))) t :=
  leftD (leftD (rightD h))
theorem dw : HasDerivAt (fun r => w (c r)) (κ/2*(electric (c t) + mass μ (c t))) t :=
  rightD (leftD (rightD h))
theorem da : HasDerivAt (fun r => a (c r)) (m (c t) ^ 2*E (c t)) t :=
  leftD (leftD (rightD (rightD h)))
theorem dE : HasDerivAt (fun r => E (c r)) (-(e^2*R (c t) ^ 2*a (c t)*f (c t) ^ 2)) t :=
  rightD (leftD (rightD (rightD h)))
theorem df : HasDerivAt (fun r => f (c r)) (p (c t)) t := leftD (rightD (rightD (rightD h)))
theorem dp : HasDerivAt (fun r => p (c r))
    (-(R (c t) ^ 2*(e^2*a (c t) ^ 2+μ^2*m (c t) ^ 2)*f (c t))) t :=
  rightD (rightD (rightD (rightD h)))
theorem dm : HasDerivAt (fun r => m (c r)) (m (c t)*v (c t)) t := h.du.exp
theorem dR : HasDerivAt (fun r => R (c r)) (R (c t)*w (c t)) t := h.dy.exp
end Sol
end EMKG.Full.Geometry.Charged
