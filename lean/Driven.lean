import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Comparison for a positive energy with a time-independent driving budget.
The lower equivalence constant r also weights the added budget. No
division by the instantaneous error or its square root is needed.
-/
namespace EMKG.Full
open Set Real

theorem driven_bound (E F : ℝ → ℝ) (M r B L τ t : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (h : ∀ s ∈ Set.Icc 0 τ, r * F s ≤ E s ∧ E s ≤ B * F s ∧
      DifferentiableAt ℝ E s ∧ deriv E s ≤ L * (F s + M))
    (ht : t ∈ Set.Icc 0 τ) :
    r * F t + r * M ≤ (B * F 0 + r * M) * Real.exp (L / r * t) := by
  let G := fun s => E s + r * M
  have hd (s : ℝ) (hs : s ∈ Icc 0 τ) : HasDerivAt G (deriv E s) s :=
    (h s hs).2.2.1.hasDerivAt.add_const _
  have hc : ContinuousOn G (Icc 0 τ) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have h₀ : G 0 ≤ B * F 0 + r * M :=
    add_le_add_left (h 0 ⟨le_rfl, ht.1.trans ht.2⟩).2.1 _
  have hp (s : ℝ) (hs : s ∈ Ico 0 τ) : deriv E s ≤ L / r * G s + 0 := by
    have H := h s ⟨hs.1, hs.2.le⟩
    rw [add_zero]
    calc
      _ ≤ L * (F s + M) := H.2.2.2
      _ = L / r * (r * F s + r * M) := by
        rw [← mul_add, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left H.1 _) (div_nonneg hL hr.le)
  have hg := le_gronwallBound_of_liminf_deriv_right_le hc
    (fun s hs _ hε =>
      ((hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt (s := Ici s)).liminf_right_slope_le hε)
    h₀ hp t ht
  rw [gronwallBound_ε0, sub_zero] at hg
  exact (add_le_add_left (h t ht).1 _).trans hg

/-- Conversion from a squared error and a squared driving budget of order
h⁴ to a norm bound uniform on the entire time interval. -/
theorem driven_readout (F : ℝ → ℝ) (M r B L τ t h A D : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (hB : 0 ≤ B) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hinit : F 0 ≤ A * h ^ 4) (hbudget : M ≤ D * h ^ 4)
    (ht : t ∈ Set.Icc 0 τ)
    (he : r * F t + r * M ≤ (B * F 0 + r * M) * Real.exp (L / r * t)) :
    √(F t) ≤ √((B * A + r * D) / r * Real.exp (L / r * τ)) * h ^ 2 := by
  have hi : B * F 0 + r * M ≤ (B * A + r * D) * h ^ 4 := by
    linarith only [mul_le_mul_of_nonneg_left hinit hB, mul_le_mul_of_nonneg_left hbudget hr.le]
  have hx := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (div_nonneg hL hr.le))
  have hz := he.trans (mul_le_mul hi hx (exp_pos _).le (by positivity))
  have hs : F t ≤ ((B * A + r * D) / r * Real.exp (L / r * τ)) * (h ^ 2) ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith only [hz, mul_nonneg hr.le hM]
  simpa only [Real.sqrt_mul (by positivity : 0 ≤ (B * A + r * D) / r *
    Real.exp (L / r * τ)), Real.sqrt_sq (sq_nonneg h)] using Real.sqrt_le_sqrt hs

theorem driven_second_order (E F : ℝ → ℝ) (M r B L τ t h A D : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (hB : 0 ≤ B) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hinit : F 0 ≤ A * h ^ 4) (hbudget : M ≤ D * h ^ 4)
    (hE : ∀ s ∈ Set.Icc 0 τ, r * F s ≤ E s ∧ E s ≤ B * F s ∧
      DifferentiableAt ℝ E s ∧ deriv E s ≤ L * (F s + M))
    (ht : t ∈ Set.Icc 0 τ) :
    √(F t) ≤ √((B * A + r * D) / r * Real.exp (L / r * τ)) * h ^ 2 :=
  driven_readout F M r B L τ t h A D hr hL hB hA hD hM hinit hbudget ht
    (driven_bound E F M r B L τ t hr hL hE ht)

#print axioms driven_bound
#print axioms driven_readout
#print axioms driven_second_order
end EMKG.Full
