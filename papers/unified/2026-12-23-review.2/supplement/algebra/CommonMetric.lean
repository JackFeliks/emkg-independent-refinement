import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A common inner product on the oscillator plane. The matrix of the form
is [[a,b],[b,c]]. The two generators act by (x,y) ↦ (y/v, -v ω² x).
The reduction to this plane and the interpretation of the upper bounds
as full logarithmic norms are separate arguments.
-/
noncomputable section
namespace Midpoint

def planePair (a b c x y z t : ℝ) : ℝ :=
  x * (a*z + b*t) + y * (b*z + c*t)

def PlaneSPD (a b c : ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < planePair a b c x y x y

def planeRayleigh (a b c v ω x y : ℝ) : ℝ :=
  planePair a b c x y (y/v) (-v*ω^2*x) / planePair a b c x y x y

def planeRate (v ω r : ℝ) : ℝ :=
  ω/2 * (r/(v*ω) - v*ω/r)

/-- The same positive radius works for both signs and every positive v. -/
theorem signed_tests {a b c ω : ℝ} (hP : PlaneSPD a b c) (hω : 0 < ω) :
    ∃ r : ℝ, 0 < r ∧ a = c*r^2 ∧ ∀ v : ℝ, 0 < v →
      planeRayleigh a b c v ω 1 r = planeRate v ω r ∧
      planeRayleigh a b c v ω 1 (-r) = -planeRate v ω r := by
  have ha : 0 < a := by simpa [planePair] using hP 1 0 (.inl one_ne_zero)
  have hc : 0 < c := by simpa [planePair] using hP 0 1 (.inr one_ne_zero)
  let r := Real.sqrt (a/c)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos ha hc)
  have he : a = c*r^2 := by
    dsimp [r]
    rw [Real.sq_sqrt (div_pos ha hc).le, mul_div_cancel₀ _ hc.ne']
  refine ⟨r, hr, he, ?_⟩
  intro v hv
  unfold planeRayleigh planeRate
  constructor
  · apply (div_eq_iff (hP 1 r (.inl one_ne_zero)).ne').mpr
    rw [he]
    unfold planePair
    field_simp
    ring
  · apply (div_eq_iff (hP 1 (-r) (.inl one_ne_zero)).ne').mpr
    rw [he]
    unfold planePair
    field_simp
    ring

private theorem rate_mono {v ω r s : ℝ} (hv : 0 < v) (hω : 0 < ω)
    (hr : 0 < r) (hrs : r ≤ s) : planeRate v ω r ≤ planeRate v ω s :=
  mul_le_mul_of_nonneg_left (sub_le_sub
    (div_le_div_of_nonneg_right hrs (mul_pos hv hω).le)
    (div_le_div_of_nonneg_left (mul_pos hv hω).le hr hrs)) (half_pos hω).le

private theorem rate_at_balance {v w ω : ℝ} (hv : 0 < v) (hw : 0 < w) (hω : 0 < ω) :
    planeRate v ω (ω * Real.sqrt v * Real.sqrt w) =
      ω/2 * (Real.sqrt (w/v) - Real.sqrt (v/w)) := by
  have hx := Real.sqrt_pos.mpr hv
  have hy := Real.sqrt_pos.mpr hw
  rw [planeRate, Real.sqrt_div hw.le, Real.sqrt_div hv.le,
      ← Real.sq_sqrt hv.le, Real.sqrt_sq hx.le]
  field_simp

/-- It suffices for μ₁ and μ₂ to bound the quotients on the line x = 1
for their respective generators, with the same positive definite form. -/
theorem common_metric_lower {a b c v₁ v₂ ω μ₁ μ₂ : ℝ}
    (hP : PlaneSPD a b c) (hv : 0 < v₁) (hlt : v₁ < v₂) (hω : 0 < ω)
    (h₁ : ∀ y : ℝ, planeRayleigh a b c v₁ ω 1 y ≤ μ₁)
    (h₂ : ∀ y : ℝ, planeRayleigh a b c v₂ ω 1 y ≤ μ₂) :
    ω/2 * (Real.sqrt (v₂/v₁) - Real.sqrt (v₁/v₂)) ≤ max μ₁ μ₂ := by
  have hw := hv.trans hlt
  obtain ⟨r, hr, _, tests⟩ := signed_tests hP hω
  let t := ω * Real.sqrt v₁ * Real.sqrt v₂
  have ht : 0 < t := mul_pos (mul_pos hω (Real.sqrt_pos.mpr hv)) (Real.sqrt_pos.mpr hw)
  rcases le_total t r with h | h
  · apply le_max_of_le_left
    calc
      _ = planeRate v₁ ω t := (rate_at_balance hv hw hω).symm
      _ ≤ planeRate v₁ ω r := rate_mono hv hω ht h
      _ = planeRayleigh a b c v₁ ω 1 r := (tests v₁ hv).1.symm
      _ ≤ μ₁ := h₁ r
  · apply le_max_of_le_right
    calc
      _ = -planeRate v₂ ω t := by
        dsimp [t]
        rw [mul_right_comm ω (Real.sqrt v₁) (Real.sqrt v₂), rate_at_balance hw hv hω]
        ring
      _ ≤ -planeRate v₂ ω r := neg_le_neg (rate_mono hw hω hr h)
      _ = planeRayleigh a b c v₂ ω 1 (-r) := (tests v₂ hw).2.symm
      _ ≤ μ₂ := h₂ (-r)

#print axioms signed_tests
#print axioms common_metric_lower
end Midpoint
