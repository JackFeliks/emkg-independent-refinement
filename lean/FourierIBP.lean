import FourierBound

/-! Skew differentiation and symmetric coefficient multiplication on
a finite set of frequencies. There is no assumption that a product of
two compressed operators agrees with the compression of the product. -/

noncomputable section
namespace EMKG.TimeRef
open Finset
set_option maxHeartbeats 1500000

variable {ι H V : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V]
  (x : ι → V) (q : V → ℝ) (R : H →L[ℝ] H) (M : V → H →L[ℝ] H)
  (D T : Modes ι H →L[ℝ] Modes ι H)

/-- Multiplication by the imaginary unit is encoded by a real
skew-adjoint contraction R. The directional frequency q need only
be non-expanding on the given frequencies. -/
theorem derivative_commutator (Ω : Finset V) (w : Modes ι H)
    (hx : Function.Injective x) (covers : ∀ i j, x i - x j ∈ Ω)
    (lip : ∀ i j, |q (x i)-q (x j)| ≤ ‖x i-x j‖)
    (cap : ∀ a, ‖R a‖ ≤ ‖a‖) (linear : ∀ d a, R (M d a) = M d (R a))
    (diag : ∀ u i, D u i = q (x i) • R (u i))
    (conv : ∀ u i, T u i = ∑ j, M (x i-x j) (u j)) :
    ‖D (T w) - T (D w)‖ ≤ (∑ d ∈ Ω, ‖d‖ * ‖M d‖) * ‖w‖ := by
  refine convolution_l2 x hx Ω covers (fun d => ‖d‖ * ‖M d‖)
    (fun d => mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ _ ?_
  intro i
  rw [PiLp.sub_apply,diag,conv,conv,map_sum,Finset.smul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [diag,map_smul,linear,← sub_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
  refine mul_le_mul (lip i j) ?_ (norm_nonneg _) (norm_nonneg _)
  exact ((M (x i-x j)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (cap _) (norm_nonneg _))

omit [NormedAddCommGroup V] in
theorem skew_derivative (skew : ∀ a b, inner ℝ (R a) b = -inner ℝ a (R b))
    (diag : ∀ u i, D u i = q (x i) • R (u i)) (u v : Modes ι H) :
    inner ℝ (D u) v = -inner ℝ u (D v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [diag,diag,real_inner_smul_left,real_inner_smul_right,skew,mul_neg]

theorem convolution_symmetric
    (conv : ∀ u i, T u i = ∑ j, M (x i-x j) (u j))
    (sym : ∀ d a b, inner ℝ a (M d b) = inner ℝ (M (-d) a) b)
    (u v : Modes ι H) : inner ℝ u (T v) = inner ℝ (T u) v := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [conv,inner_sum,sum_inner]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    by rw [sym,neg_sub]

/-- The factor 1/2 is from pairing the commutator with w twice. -/
theorem fourier_ibp (Ω : Finset V) (w : Modes ι H)
    (hx : Function.Injective x) (covers : ∀ i j, x i - x j ∈ Ω)
    (lip : ∀ i j, |q (x i)-q (x j)| ≤ ‖x i-x j‖)
    (cap : ∀ a, ‖R a‖ ≤ ‖a‖) (linear : ∀ d a, R (M d a) = M d (R a))
    (skew : ∀ a b, inner ℝ (R a) b = -inner ℝ a (R b))
    (diag : ∀ u i, D u i = q (x i) • R (u i))
    (conv : ∀ u i, T u i = ∑ j, M (x i-x j) (u j))
    (sym : ∀ u v, inner ℝ u (T v) = inner ℝ (T u) v) :
    |inner ℝ (T w) (D w)| ≤ ((∑ d ∈ Ω, ‖d‖ * ‖M d‖)/2)*‖w‖^2 := by
  have bound := derivative_commutator x q R M D T Ω w hx covers lip cap linear diag conv
  have eq : inner ℝ (D (T w) - T (D w)) w = -2 * inner ℝ (T w) (D w) := by
    rw [inner_sub_left,skew_derivative x q R D skew diag,
      real_inner_comm w (T (D w)), sym]
    ring
  have est := (abs_real_inner_le_norm (D (T w) - T (D w)) w).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg w))
  rw [eq,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at est
  linarith only [est]

#print axioms derivative_commutator
#print axioms skew_derivative
#print axioms convolution_symmetric
#print axioms fourier_ibp
end EMKG.TimeRef
