import Mathlib

/-! A cutoff-independent first Fourier moment on the three-torus. The
frequency norm is the maximum of the absolute coordinate values.
The coefficient amplitudes in the final estimate may be signed. -/
noncomputable section
namespace EMKG.Uniform

abbrev Freq := Fin 3 → ℤ

def wt (s : ℕ) (n : Freq) : ℝ := (1+‖n‖)^s

private theorem series1 : Summable (fun n : ℤ => ((1+‖n‖)⁻¹)^2) := by
  have hp := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    Nat.succ_injective
  apply Summable.of_nat_of_neg
  · simpa only [Function.comp_def,Int.norm_natCast,Nat.cast_succ,inv_pow,one_div,
      add_comm (1:ℝ)] using hp
  · simpa only [Function.comp_def,norm_neg,Int.norm_natCast,Nat.cast_succ,inv_pow,one_div,
      add_comm (1:ℝ)] using hp

theorem series3 : Summable (fun d : Freq => ((1+‖d‖)⁻¹)^6) := by
  let g := fun n : ℤ => ((1+‖n‖)⁻¹)^2
  have pos : 0 ≤ g := fun _ => sq_nonneg _
  have tri := series1.mul_of_nonneg (series1.mul_of_nonneg series1 pos pos)
    pos (fun _ => mul_nonneg (pos _) (pos _))
  let p := fun d : Freq => (d 0,d 1,d 2)
  have inj : Function.Injective p := by
    intro d e h
    simp only [p,Prod.mk.injEq] at h
    funext j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (tri.comp_injective inj)
  intro d
  change _ ≤ g (d 0) * (g (d 1) * g (d 2))
  have one (j : Fin 3) : ((1+‖d‖)⁻¹)^2 ≤ g (d j) := by
    unfold g
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact inv_anti₀ (by positivity) (add_le_add_right (norm_le_pi_norm d j) 1)
  have hh : 0 ≤ ((1+‖d‖)⁻¹)^2 := sq_nonneg _
  rw [show ((1+‖d‖)⁻¹)^6 = ((1+‖d‖)⁻¹)^2 *
      (((1+‖d‖)⁻¹)^2 * ((1+‖d‖)⁻¹)^2) by ring]
  exact mul_le_mul (one 0) (mul_le_mul (one 1) (one 2) hh (pos _)) (mul_nonneg hh hh) (pos _)

private theorem loss_bound {s : ℕ} (hs : 4 ≤ s) (d : Freq) :
    ((1+‖d‖)/wt s d)^2 ≤ ((1+‖d‖)⁻¹)^6 := by
  have t : 0 < 1+‖d‖ := by positivity
  have h : (1+‖d‖)/wt s d ≤ ((1+‖d‖)⁻¹)^3 := by
    refine le_trans (div_le_div_of_nonneg_left t.le (pow_pos t 4)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg d)) hs)) ?_
    exact le_of_eq (by field_simp)
  rw [show ((1+‖d‖)⁻¹)^6 = (((1+‖d‖)⁻¹)^3)^2 by ring]
  exact pow_le_pow_left₀ (by unfold wt; positivity) h 2

theorem moment_budget : ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℕ), 4 ≤ s →
    ∀ (Ω : Finset Freq) (f : Freq → ℝ) (B : ℝ), 0 ≤ B →
    (∑ d ∈ Ω, (wt s d * f d)^2) ≤ B^2 → (∑ d ∈ Ω, (1+‖d‖)*f d) ≤ C*B := by
  let t := ∑' d : Freq, ((1+‖d‖)⁻¹)^6
  have ht : 0 ≤ t := tsum_nonneg fun _ => by positivity
  refine ⟨max 1 (Real.sqrt t),le_max_left _ _,?_⟩
  intro s hs Ω f B hB budget
  have H : (∑ d ∈ Ω, ((1+‖d‖)/wt s d)^2) ≤ t :=
    (Finset.sum_le_sum fun d _ => loss_bound hs d).trans
      (series3.sum_le_tsum Ω (fun _ _ => by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
  apply le_of_sq_le_sq _ (by positivity)
  have eq (d : Freq) : (1+‖d‖)*f d = (1+‖d‖)/wt s d * (wt s d * f d) := by
    have pos : 0 < wt s d := by unfold wt; positivity
    field_simp
  rw [mul_pow,Real.sq_sqrt ht]
  simp_rw [eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Ω _ _).trans
    (mul_le_mul H budget (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht)

#print axioms series3
#print axioms moment_budget
end EMKG.Uniform
