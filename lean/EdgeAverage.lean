import SignedQuotient

/-! Signed edge averages with the base at the tail or the physical midpoint. -/
noncomputable section
namespace EMKG.Full
open scoped ContDiff
universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def edgeAverage (f : E → F) (w : E) (p : ℝ × E) : F :=
  ∫ θ in (0:ℝ)..1, f (p.2 + (θ * p.1) • w)

theorem edgeAverage_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (w : E) :
    ContDiff ℝ ∞ (edgeAverage f w) := by
  exact smooth_average (g := fun p : (ℝ × E) × ℝ => f (p.1.2 + (p.2 * p.1.1) • w))
    (hf.comp (by fun_prop : ContDiff ℝ ∞
      (fun p : (ℝ × E) × ℝ => p.1.2 + (p.2 * p.1.1) • w)))

theorem edgeAverage_zero [CompleteSpace F] (f : E → F) (w x : E) :
    edgeAverage f w (0,x) = f x := by
  simp [edgeAverage]

/-- Reversing the step and starting at the far endpoint describes the
same average in positive-tail coordinates. -/
theorem edgeAverage_reverse (f : E → F) (w x : E) (h : ℝ) :
    edgeAverage f w (-h,x + h • w) = edgeAverage f w (h,x) := by
  let g (θ : ℝ) := f (x + (θ*h) • w)
  have he (θ : ℝ) : f (x + h • w + (θ * -h) • w) = g (1-θ) := by
    unfold g
    congr 1
    module
  change (∫ θ in (0:ℝ)..1, f (x + h • w + (θ * -h) • w)) = ∫ θ in (0:ℝ)..1, g θ
  simp only [he, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- A fixed physical midpoint is convenient for sampling the time
derivative of a link. The function f may itself be the velocity profile. -/
def centeredAverage (f : E → F) (w : E) (p : ℝ × E) : F :=
  ∫ θ in (-(1/2):ℝ)..(1/2), f (p.2 + (θ * p.1) • w)

theorem centeredAverage_eq (f : E → F) (w y : E) (h : ℝ) :
    centeredAverage f w (h,y) = edgeAverage f w (h,y - (h/2) • w) := by
  let g (θ : ℝ) := f (y + (θ*h) • w)
  have he (θ : ℝ) : f (y - (h/2) • w + (θ*h) • w) = g (θ-1/2) := by
    unfold g
    congr 1
    module
  have H := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1) g (1/2)
  rw [zero_sub, show (1:ℝ) - 1/2 = 1/2 by norm_num] at H
  change (∫ θ in (-(1/2):ℝ)..(1/2), g θ) =
    ∫ θ in (0:ℝ)..1, f (y - (h/2) • w + (θ*h) • w)
  simp only [he]
  exact H.symm

theorem centeredAverage_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (w : E) :
    ContDiff ℝ ∞ (centeredAverage f w) := by
  have he : centeredAverage f w =
      edgeAverage f w ∘ (fun p : ℝ × E => (p.1, p.2 - (p.1/2) • w)) :=
    funext fun p => centeredAverage_eq f w p.2 p.1
  rw [he]
  exact (edgeAverage_smooth hf w).comp (by fun_prop)

theorem centeredAverage_zero [CompleteSpace F] (f : E → F) (w y : E) :
    centeredAverage f w (0,y) = f y := by
  simp [centeredAverage_eq, edgeAverage_zero]

theorem centeredAverage_even (f : E → F) (w y : E) (h : ℝ) :
    centeredAverage f w (-h,y) = centeredAverage f w (h,y) := by
  rw [centeredAverage_eq, centeredAverage_eq,
    show y - (-h/2) • w = y - (h/2) • w + h • w by module, edgeAverage_reverse]

#print axioms edgeAverage_smooth
#print axioms edgeAverage_zero
#print axioms edgeAverage_reverse
#print axioms centeredAverage_eq
#print axioms centeredAverage_smooth
#print axioms centeredAverage_zero
#print axioms centeredAverage_even
end EMKG.Full
