import Mathlib

/-! Energy at a midpoint and the change to the metrics of its two endpoints.
The continuous bilinear form in each statement is frozen at the stage.
No bound on the norm of the principal velocity is required. -/
noncomputable section
namespace EMKG.TimeRef

/-- The one-sided bound on the field difference and the norm of the
reference defect suffice to control the forced stage power. -/
theorem stage_power {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (z v d : E) {C L A τ : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 ≤ A) (ht : 0 ≤ τ)
    (upper : ∀ u, B z u ≤ C*‖z‖*‖u‖) (os : B z v ≤ L*‖z‖^2)
    (res : ‖d‖ ≤ A*τ) : B z (v+d) ≤ (L+C*A)*(‖z‖^2+τ^2) := by
  have young : ‖z‖*τ ≤ ‖z‖^2+τ^2 := by
    linarith only [sq_nonneg (‖z‖-τ), mul_nonneg (norm_nonneg z) ht]
  have force := (upper d).trans (mul_le_mul_of_nonneg_left res
    (mul_nonneg hC (norm_nonneg z)))
  rw [map_add]
  linarith only [os,force,mul_le_mul_of_nonneg_left young (mul_nonneg hC hA),
    mul_nonneg hL (sq_nonneg τ)]

/-- Polarization in the common stage metric is exact. Each change of
metric adds only one endpoint error squared times the time step. -/
theorem moving_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (p q z g : E) {e₀ e₁ k D τ : ℝ}
    (hk : 0 ≤ k) (hD : 0 ≤ D) (sym : ∀ u v, B u v = B v u)
    (mid : z = (1/2:ℝ) • (p+q)) (upd : q-p = k • g)
    (power : B z g ≤ D*(‖z‖^2+τ^2))
    (left : B p p - e₀ ≤ k*D*‖p‖^2) (right : e₁ - B q q ≤ k*D*‖q‖^2) :
    e₁-e₀ ≤ k*(2*D)*(‖p‖^2+‖q‖^2+τ^2) := by
  have polar : B z (q-p) = (B q q - B p p)/2 := by
    rw [mid,map_smul,map_add]
    simp only [smul_apply, add_apply,
      map_sub, smul_eq_mul, sym p q]
    ring
  rw [upd,map_smul,smul_eq_mul] at polar
  have avg : ‖z‖^2 ≤ (‖p‖^2+‖q‖^2)/2 := by
    rw [mid,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have tri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2
    nlinarith only [tri, sq_nonneg (‖p‖-‖q‖)]
  linarith only [left,right,polar,mul_le_mul_of_nonneg_left power hk,
    mul_le_mul_of_nonneg_left avg (mul_nonneg hk hD)]

#print axioms stage_power
#print axioms moving_step
end EMKG.TimeRef
