import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuum proof, §§8 and 10. Comparison theorems from the energy
inequalities. They do not assume convergence. Deriving these inequalities
for the full nonlinear flow is a separate analytic obligation. -/
namespace Repair.Rates
open Set Real

theorem continuous_comparison {E dE : ℝ → ℝ} {a C T : ℝ}
    (hC : 0 ≤ C) (hcont : ContinuousOn E (Icc 0 T))
    (hder : ∀ t ∈ Ico 0 T, HasDerivWithinAt E (dE t) (Ici t) t)
    (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hp : ∀ t ∈ Ico 0 T, dE t ≤ C * E t + C * √(E t) * a)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    E t + a^2 ≤ (E 0 + a^2) * exp (2 * C * T) := by
  let G := fun s => E s + a^2
  have hc : ContinuousOn G (Icc 0 T) := hcont.add continuousOn_const
  have hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt G (dE s) (Ici s) s :=
    fun s hs => (hder s hs).add_const _
  have bound : ∀ s ∈ Ico 0 T, dE s ≤ 2 * C * G s + 0 := by
    intro s hs
    have hn := hE s ⟨hs.1, hs.2.le⟩
    have hy : E s + √(E s) * a ≤ 2 * (E s + a^2) := by
      nlinarith [sq_sqrt hn, sq_nonneg (√(E s) - a), sq_nonneg a]
    unfold G
    nlinarith only [hp s hs, mul_le_mul_of_nonneg_left hy hC]
  have hg := le_gronwallBound_of_liminf_deriv_right_le hc
    (fun s hs _ hr => (hd s hs).liminf_right_slope_le hr)
    (le_refl (G 0)) bound t ht
  rw [gronwallBound_ε0, sub_zero] at hg
  have hn := hE 0 ⟨le_rfl, ht.1.trans ht.2⟩
  exact hg.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (add_nonneg hn (sq_nonneg _)))

theorem absorb {x y δ : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (step : x - y ≤ δ * (x + y)) : x ≤ (1 + 4 * δ) * y := by
  have hn : 0 ≤ δ * (1 - 2*δ) * y :=
    mul_nonneg (mul_nonneg hd (by linarith)) hy
  by_contra! h
  have hp := mul_pos (show 0 < 1 - δ by linarith) (sub_pos.mpr h)
  nlinarith only [step, hn, hp]

/-- Uniform in the number of steps. Only Ck, not k/h, must be small. -/
theorem midpoint_comparison {E : ℕ → ℝ} {C k T a : ℝ} {N : ℕ}
    (hc : 0 ≤ C) (hk : 0 ≤ k) (hs : C*k ≤ 1/2)
    (hend : (N : ℝ) * k ≤ T) (hE : ∀ i ≤ N, 0 ≤ E i)
    (hp : ∀ i < N, E (i+1) - E i ≤ C*k*(E (i+1) + E i + a^2)) :
    E N + a^2 ≤ (E 0 + a^2) * exp (4*C*T) := by
  have h0 := add_nonneg (hE 0 (Nat.zero_le _)) (sq_nonneg a)
  have aux : ∀ i ≤ N, E i + a^2 ≤ (E 0 + a^2) * exp (4*C*((i : ℝ)*k)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hn : i < N := hi
      have h := absorb (x := E (i+1) + a^2)
        (add_nonneg (hE i hn.le) (sq_nonneg a)) (mul_nonneg hc hk) hs
        (by nlinarith only [hp i hn, mul_nonneg (mul_nonneg hc hk) (sq_nonneg a)])
      apply h.trans
      calc
        _ ≤ exp (4 * (C*k)) * ((E 0 + a^2) * exp (4*C*((i : ℝ)*k))) := by
          apply mul_le_mul _ (ih hn.le) (add_nonneg (hE i hn.le) (sq_nonneg a)) (exp_pos _).le
          simpa only [add_comm] using add_one_le_exp (4*(C*k))
        _ = _ := by
          rw [← mul_assoc, mul_comm _ (E 0 + a^2), mul_assoc, ← exp_add, Nat.cast_succ]
          congr 2
          ring
  exact (aux N le_rfl).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hend (by positivity))) h0)

/-- Finitely many small *canonical* residuals suffice, including the
inverse mesh factor from the divergence. This is a norm-level statement. -/
theorem accumulated_gauss {g : ℕ → ℝ} {h k C T : ℝ} {N : ℕ}
    (hh : 0 < h) (hc : 0 ≤ C) (hend : (N : ℝ)*k ≤ T)
    (hr : ∀ i < N, g (i+1) - g i ≤ (1/h) * (C*k*h*(h^2+k^2))) :
    g N ≤ g 0 + C*T*(h^2+k^2) := by
  have aux : ∀ i ≤ N, g i ≤ g 0 + C*((i : ℝ)*k)*(h^2+k^2) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hn : i < N := hi
      have he : (1/h)*(C*k*h*(h^2+k^2)) = C*k*(h^2+k^2) := by field_simp
      have hs := hr i hn
      rw [he] at hs
      rw [Nat.cast_succ]
      nlinarith only [hs, ih hn.le]
  exact (aux N le_rfl).trans (by gcongr)

/-- Turn either energy estimate into an error estimate. The constant
contains only the initial bound, coercivity and the time growth factor. -/
theorem readout {e E E₀ a K B A : ℝ} (ha : 0 ≤ a)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcontrol : e^2 ≤ K*E) (hinit : E₀ ≤ B*a^2)
    (henergy : E + a^2 ≤ (E₀ + a^2)*A) :
    e ≤ √(K*(B+1)*A)*a := by
  have h₁ : E ≤ (B+1)*a^2*A := by
    nlinarith only [henergy, sq_nonneg a, mul_le_mul_of_nonneg_right hinit hA]
  have h₂ : e^2 ≤ (√(K*(B+1)*A)*a)^2 := by
    rw [mul_pow, sq_sqrt (by positivity)]
    nlinarith only [hcontrol, mul_le_mul_of_nonneg_left h₁ hK]
  exact le_of_sq_le_sq h₂ (by positivity)

#print axioms continuous_comparison
#print axioms midpoint_comparison
#print axioms accumulated_gauss
#print axioms readout
end Repair.Rates
