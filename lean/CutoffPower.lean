import Mathlib

/-! One-sided estimate at a regularized continuum stage.
The Hilbert vector can contain all differentiated slots. Growth of
the principal part with the cutoff cancels the commutator loss. -/

noncomputable section
namespace EMKG.TimeRef

theorem cutoff_power {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J S : H →L[ℝ] H) (v principal rest : H) {m L : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    (adj : ∀ a b, inner ℝ a (J b) = inner ℝ (J a) b)
    (mult : ‖S v‖ ≤ L*‖v‖) (contract : ∀ a, ‖J a‖ ≤ ‖a‖)
    (comm : ‖J (S v)-S (J v)‖ ≤ L/m*‖v‖)
    (growth : ‖principal‖ ≤ L*m*‖v‖)
    (ibp : inner ℝ (S (J v)) principal ≤ L*‖J v‖^2)
    (rem : ‖rest‖ ≤ L*‖v‖) :
    inner ℝ (S v) (J (principal+rest)) ≤ (L+2*L^2)*‖v‖^2 := by
  have err : inner ℝ (J (S v)-S (J v)) principal ≤ L^2*‖v‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul comm growth (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have tail : inner ℝ (J (S v)) rest ≤ L^2*‖v‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul ((contract _).trans mult) rem (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have top := ibp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (contract v) 2) hL)
  rw [inner_sub_left] at err
  rw [adj, inner_add_right]
  linarith only [err,tail,top]

#print axioms cutoff_power
end EMKG.TimeRef
