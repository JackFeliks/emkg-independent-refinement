import GowdyMode
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Reconstruction of the initial metric potential on the spatial circle from
scalar position and velocity. The total scalar momentum is the exact
obstruction to periodicity at nonzero coupling. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Real Function
open scoped ContDiff

variable {F P : ℝ → ℝ}

def uInit (κ C : ℝ) (F P : ℝ → ℝ) (x : ℝ) : ℝ :=
  C + κ/2 * primitive (fun y => P y * deriv F y) x

theorem uInit_at_zero (κ C : ℝ) (F P : ℝ → ℝ) : uInit κ C F P 0 = C := by
  simp [uInit,primitive]

private theorem momentum_smooth (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (fun x => P x*deriv F x) := hP.mul (contDiff_infty_iff_deriv.mp hF).2

private theorem momentum_periodic (perF : Periodic F (2*π)) (perP : Periodic P (2*π)) :
    Periodic (fun x => P x*deriv F x) (2*π) := by
  have E : (fun y => F (y+2*π)) = F := funext perF
  intro x
  change P (x+2*π)*deriv F (x+2*π) = P x*deriv F x
  rw [perP x,← deriv_comp_add_const, E]

theorem uInit_hasDeriv (κ C : ℝ) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P) (x : ℝ) :
    HasDerivAt (uInit κ C F P) (κ/2 * (P x*deriv F x)) x :=
  ((primitive_rate (momentum_smooth hF hP).continuous x).const_mul (κ/2)).const_add C

theorem uInit_smooth (κ C : ℝ) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (uInit κ C F P) :=
  contDiff_const.add (contDiff_const.mul (primitive_smooth (momentum_smooth hF hP)))

theorem uInit_winding (κ C : ℝ) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (perF : Periodic F (2*π)) (perP : Periodic P (2*π)) (x : ℝ) :
    uInit κ C F P (x+2*π) = uInit κ C F P x + κ/2 * (∫ y in 0..2*π, P y*deriv F y) := by
  have h := (momentum_periodic perF perP).intervalIntegral_add_eq_add 0 x
    (momentum_smooth hF hP).continuous.intervalIntegrable
  simp only [zero_add] at h
  simp only [uInit,primitive,h]
  ring

theorem uInit_periodic (κ C : ℝ) (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (perF : Periodic F (2*π)) (perP : Periodic P (2*π))
    (hMean : (∫ x in 0..2*π, P x*deriv F x) = 0) : Periodic (uInit κ C F P) (2*π) := by
  intro x
  rw [uInit_winding κ C hF hP perF perP, hMean, mul_zero, add_zero]

/-- Every solution of the initial spatial momentum equation is the primitive
with its own value at the origin. -/
theorem eq_uInit_of_hasDeriv {κ : ℝ} {U : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (hU : ∀ x, HasDerivAt U (κ/2 * (P x*deriv F x)) x) :
    U = uInit κ (U 0) F P := by
  let G := fun x => U x - uInit κ (U 0) F P x
  have rate (x) : HasDerivAt G 0 x := by
    simpa only [sub_self] using (hU x).fun_sub (uInit_hasDeriv κ (U 0) hF hP x)
  funext x
  have E := is_const_of_deriv_eq_zero (fun y => (rate y).differentiableAt) (fun y => (rate y).deriv) x 0
  simpa only [G,uInit_at_zero,sub_self,sub_eq_zero] using E

theorem momentum_mean_zero_of_periodic_metric {κ : ℝ} (hk : κ ≠ 0) {U : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P) (perU : Periodic U (2*π))
    (hU : ∀ x, HasDerivAt U (κ/2 * (P x*deriv F x)) x) :
    (∫ x in 0..2*π, P x*deriv F x) = 0 := by
  have E := congrFun (eq_uInit_of_hasDeriv hF hP hU) (2*π)
  have W := perU 0
  simp only [zero_add] at W
  rw [W] at E
  have H : κ/2 * (∫ x in 0..2*π, P x*deriv F x) = 0 := by
    simp only [uInit,primitive] at E
    linarith
  exact (mul_eq_zero.mp H).resolve_left (div_ne_zero hk (by norm_num))

/-- The zero-momentum condition classifies existence and uniqueness on the
circle once the additive normalization has been chosen. -/
theorem periodic_metric_existsUnique_iff (κ C : ℝ) (hk : κ ≠ 0)
    (hF : ContDiff ℝ ∞ F) (hP : ContDiff ℝ ∞ P)
    (perF : Periodic F (2*π)) (perP : Periodic P (2*π)) :
    (∃! U : ℝ → ℝ, U 0 = C ∧ ContDiff ℝ ∞ U ∧ Periodic U (2*π) ∧
      ∀ x, HasDerivAt U (κ/2 * (P x*deriv F x)) x) ↔
      (∫ x in 0..2*π, P x*deriv F x) = 0 := by
  constructor
  · rintro ⟨U,⟨_,_,pU,dU⟩,_⟩
    exact momentum_mean_zero_of_periodic_metric hk hF hP pU dU
  · intro hm
    refine ⟨uInit κ C F P, ⟨uInit_at_zero κ C F P,uInit_smooth κ C hF hP,
      uInit_periodic κ C hF hP perF perP hm,uInit_hasDeriv κ C hF hP⟩,?_⟩
    rintro U ⟨h0,_,_,dU⟩
    simpa only [h0] using eq_uInit_of_hasDeriv hF hP dU

/-- Equal reflection parity of the scalar position and velocity (both even)
makes the total momentum vanish. No smoothness assumption is needed for this
symmetry identity because Lean's total derivative respects reflection. -/
theorem momentum_mean_zero_of_even (perF : Periodic F (2*π)) (perP : Periodic P (2*π))
    (evenF : ∀ x, F (-x)=F x) (evenP : ∀ x, P (-x)=P x) :
    (∫ x in 0..2*π, P x*deriv F x) = 0 := by
  let g := fun x => P x*deriv F x
  have per : Periodic g (2*π) := momentum_periodic perF perP
  have eF : (fun y => F (-y)) = F := funext evenF
  have odd (x) : g (-x) = -g x := by
    have H := deriv_comp_neg F x
    rw [eF] at H
    change P (-x)*deriv F (-x) = -(P x*deriv F x)
    rw [evenP, H, mul_neg,neg_neg]
  have reflected : (fun x => g (2*π-x)) = fun x => -g x := funext fun x => by
    rw [show 2*π-x = -x+2*π by ring, per, odd]
  have E := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π) g (2*π)
  rw [reflected, intervalIntegral.integral_neg, sub_self, sub_zero] at E
  change (∫ x in 0..2*π, g x) = 0
  linarith

end EMKG.Full.Geometry.Gowdy
