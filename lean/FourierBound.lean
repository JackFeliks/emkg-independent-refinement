import CutoffPower

/-! Finite frequency restrictions. The differences of frequencies are
taken in the ambient normed space, with no wrap-around convention.
The coefficients may be real linear operators on any real Hilbert space,
including the underlying real space of a complex coefficient fibre. -/

noncomputable section
namespace EMKG.TimeRef
open Finset
set_option maxHeartbeats 1400000

variable {ι H V : Type} [Fintype ι] [NormedAddCommGroup H] [NormedAddCommGroup V]

abbrev Modes (ι H : Type) := PiLp 2 (fun _ : ι => H)

/-- Schur's estimate with row and column sums bounded by the same number. -/
theorem matrix_l2 (w : ι → ι → ℝ) (z v : Modes ι H) {A : ℝ} (hA : 0 ≤ A)
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j ≤ A)
    (col : ∀ j, ∑ i, w i j ≤ A)
    (bound : ∀ i, ‖z i‖ ≤ ∑ j, w i j * ‖v j‖) : ‖z‖ ≤ A*‖v‖ := by
  have one (i : ι) : ‖z i‖^2 ≤ A * ∑ j, w i j * ‖v j‖^2 := by
    have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (r := fun j => w i j * ‖v j‖) (f := w i) (g := fun j => w i j * ‖v j‖^2)
      (fun j _ => pos i j) (fun j _ => mul_nonneg (pos i j) (sq_nonneg _))
      (fun j _ => by exact le_of_eq (by ring))
    exact ((pow_le_pow_left₀ (norm_nonneg _) (bound i) 2).trans cs).trans
      (mul_le_mul_of_nonneg_right (row i)
        (sum_nonneg (fun j _ => mul_nonneg (pos i j) (sq_nonneg _))))
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2 _ z,mul_pow,PiLp.norm_sq_eq_of_L2 _ v]
  refine (sum_le_sum (fun i _ => one i)).trans ?_
  rw [← mul_sum, sum_comm, sq A, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

theorem convolution_l2 (x : ι → V) (hx : Function.Injective x) (Ω : Finset V)
    (covers : ∀ i j, x i - x j ∈ Ω) (w : V → ℝ) (pos : ∀ d, 0 ≤ w d)
    (z v : Modes ι H) (bound : ∀ i, ‖z i‖ ≤ ∑ j, w (x i - x j) * ‖v j‖) :
    ‖z‖ ≤ (∑ d ∈ Ω, w d) * ‖v‖ := by
  classical
  have embed (f : ι → V) (hf : Function.Injective f) (hfΩ : ∀ i, f i ∈ Ω) :
      ∑ i, w (f i) ≤ ∑ d ∈ Ω, w d := by
    have sub : univ.image f ⊆ Ω := by
      intro d hd
      obtain ⟨i,_,rfl⟩ := mem_image.mp hd
      exact hfΩ i
    rw [← sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => pos d)
  refine matrix_l2 (fun i j => w (x i - x j)) z v
    (sum_nonneg (fun d _ => pos d)) (fun _ _ => pos _) ?_ ?_ bound
  · intro i
    exact embed (fun j => x i - x j) (fun _ _ h => hx (sub_right_injective h)) (covers i)
  · intro j
    exact embed (fun i => x i - x j) (fun _ _ h => hx (sub_left_injective h)) (fun i => covers i j)

variable [InnerProductSpace ℝ H] [NormedSpace ℝ V]
    (x : ι → V) (χ : V → ℝ) (M : V → H →L[ℝ] H)
    (J S : Modes ι H →L[ℝ] Modes ι H) {m : ℝ}

/-- Subtract the symbols before estimating the matrix convolution.
The coefficient budget contains a first frequency moment. -/
theorem cutoff_commutator (Ω : Finset V) (v : Modes ι H) {K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hx : Function.Injective x)
    (covers : ∀ i j, x i - x j ∈ Ω)
    (lip : ∀ a b, |χ a - χ b| ≤ K*‖a-b‖)
    (diag : ∀ u i, J u i = χ (m⁻¹ • x i) • u i)
    (conv : ∀ u i, S u i = ∑ j, M (x i-x j) (u j)) :
    ‖J (S v) - S (J v)‖ ≤ K/m * (∑ d ∈ Ω, ‖d‖ * ‖M d‖) * ‖v‖ := by
  let w := fun d => K/m * (‖d‖ * ‖M d‖)
  rw [mul_sum]
  refine convolution_l2 x hx Ω covers w (fun d => by unfold w; positivity) _ _ ?_
  intro i
  rw [PiLp.sub_apply,diag,conv,conv,Finset.smul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [diag,map_smul,← sub_smul,norm_smul,Real.norm_eq_abs]
  have l := lip (m⁻¹ • x i) (m⁻¹ • x j)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ m⁻¹)] at l
  refine (mul_le_mul l ((M (x i-x j)).le_opNorm (v j)) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold w
  ring

/-- The diagonal real cutoff is a self-adjoint contraction. -/
theorem diagonal_bounds (diag : ∀ u i, J u i = χ (m⁻¹ • x i) • u i)
    (cap : ∀ a, |χ a| ≤ 1) :
    (∀ a b, inner ℝ a (J b) = inner ℝ (J a) b) ∧ (∀ a, ‖J a‖ ≤ ‖a‖) := by
  constructor
  · intro a b
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [diag,diag,real_inner_smul_left,real_inner_smul_right]
  · intro a
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2 _ (J a), PiLp.norm_sq_eq_of_L2 _ a]
    refine sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [diag,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (cap _)

/-- Finite Fourier power estimate from coefficient moments. The only
principal estimates remaining are its growth and its signed energy. -/
theorem fourier_power (Ω : Finset V) (v principal rest : Modes ι H) {K L : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hL : 0 ≤ L) (hx : Function.Injective x)
    (covers : ∀ i j, x i - x j ∈ Ω)
    (lip : ∀ a b, |χ a - χ b| ≤ K*‖a-b‖) (cap : ∀ a, |χ a| ≤ 1)
    (diag : ∀ u i, J u i = χ (m⁻¹ • x i) • u i)
    (conv : ∀ u i, S u i = ∑ j, M (x i-x j) (u j))
    (zeroth : ∑ d ∈ Ω, ‖M d‖ ≤ L)
    (first : K * (∑ d ∈ Ω, ‖d‖ * ‖M d‖) ≤ L)
    (growth : ‖principal‖ ≤ L*m*‖v‖)
    (ibp : inner ℝ (S (J v)) principal ≤ L*‖J v‖^2)
    (rem : ‖rest‖ ≤ L*‖v‖) :
    inner ℝ (S v) (J (principal+rest)) ≤ (L+2*L^2)*‖v‖^2 := by
  obtain ⟨adj,contr⟩ := diagonal_bounds x χ J diag cap
  refine cutoff_power J S v principal rest hm hL adj ?_ contr ?_ growth ibp rem
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right zeroth (norm_nonneg _))
    apply convolution_l2 x hx Ω covers (fun d => ‖M d‖) (fun _ => norm_nonneg _)
    intro i
    rw [conv]
    exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => (M (x i-x j)).le_opNorm _))
  · have comm := cutoff_commutator x χ M J S Ω v hm hK hx covers lip diag conv
    rw [div_mul_eq_mul_div] at comm
    exact comm.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right first hm.le) (norm_nonneg _))

#print axioms diagonal_bounds
#print axioms fourier_power
#print axioms matrix_l2
#print axioms convolution_l2
#print axioms cutoff_commutator
end EMKG.TimeRef
