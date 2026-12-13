import OuterIncidence
import Uniform

/-!
# From physical squared jet means to pointwise bounds

Use the full finite character group, with normalization 1 / |G| on
coefficients. The inversion and Parseval formulas below apply to every
finite abelian group. Identifying frequencies requires that the coordinate
shifts have the prescribed character phases in a minimal frequency box.
-/
noncomputable section
namespace Repair.ProductWords
open Finset Repair.Matter Repair.Uniform Repair.OuterIncidence
open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

def coeff (f : G → ℝ) (χ : AddChar G ℂ) : ℂ :=
  (∑ x, (f x : ℂ) * χ (-x)) / (Fintype.card G : ℂ)

theorem inversion (f : G → ℝ) (x : G) :
    ∑ χ : AddChar G ℂ, coeff f χ * χ x = (f x : ℂ) := by
  classical
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  simp only [coeff, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← AddChar.map_add_eq_mul, ← mul_sum, AddChar.sum_apply_eq_ite,
    neg_add_eq_zero, mul_ite, mul_zero]
  simp [hn]

theorem parseval (f : G → ℝ) : ∑ χ : AddChar G ℂ, ‖coeff f χ‖ ^ 2 = meanSq f := by
  apply Complex.ofReal_injective
  have hc (χ : AddChar G ℂ) :
      conj (coeff f χ) = (∑ x, (f x : ℂ) * χ x) / (Fintype.card G : ℂ) := by
    simp only [coeff, map_div₀, map_sum, map_mul, Complex.conj_ofReal, map_natCast,
      ← AddChar.map_neg_eq_conj, neg_neg]
  simp only [Complex.ofReal_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, hc,
    div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  have e (x : G) : ∑ χ : AddChar G ℂ, (f x : ℂ) * χ x * coeff f χ = (f x : ℂ)^2 := by
    simp only [mul_assoc, ← mul_sum]
    rw [show (∑ χ : AddChar G ℂ, χ x * coeff f χ) = (f x : ℂ) by
      simpa only [mul_comm] using inversion f x, sq]
  simp only [e, meanSq, Repair.Energy.mass, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_natCast]

theorem coeff_dp (h : ℝ) (v : G) (f : G → ℝ) (χ : AddChar G ℂ) :
    coeff (dp h v f) χ = ((χ v - 1) / (h : ℂ)) * coeff f χ := by
  have hs : ∑ x, (f (x + v) : ℂ) * χ (-x) = χ v * ∑ x, (f x : ℂ) * χ (-x) := by
    rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight v) (fun x => χ v * ((f x : ℂ) * χ (-x)))]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.coe_addRight]
    rw [mul_left_comm, ← AddChar.map_add_eq_mul, show v + -(x + v) = -x by abel]
  simp only [coeff, dp, Complex.ofReal_div, Complex.ofReal_sub, div_mul_eq_mul_div,
    sub_mul, ← sum_div, sum_sub_distrib, hs]
  ring

theorem coeff_two (h : ℝ) (v : G) (f : G → ℝ) (χ : AddChar G ℂ) :
    ‖coeff (dp h v (dp h v f)) χ‖ =
      ‖(χ v - 1) / (h : ℂ)‖ ^ 2 * ‖coeff f χ‖ := by
  rw [coeff_dp, coeff_dp, norm_mul, norm_mul, sq, mul_assoc]

/-- Frequency indexing data only. Neither analytic estimates nor a transform
identity are fields of this structure. -/
structure Spectrum (h : ℝ) (t : Fin 3 → G) where
  mode : AddChar G ℂ → Mode
  inj : Function.Injective mode
  box : ∀ χ i, |((mode χ i : ℝ) * h) / 2| ≤ Real.pi / 2
  phase : ∀ χ i, χ (t i) = Complex.exp (Complex.I * ↑((mode χ i : ℝ) * h))

variable {h : ℝ} {t : Fin 3 → G}

omit [Fintype G] in
theorem multiplier (S : Spectrum h t) (hh : 0 < h) (χ : AddChar G ℂ) (i : Fin 3) :
    ‖(χ (t i) - 1) / (h : ℂ)‖ = chord h (S.mode χ i) := by
  rw [norm_div, S.phase, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hh,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rfl

theorem pointwise_spectral (S : Spectrum h t) (f : G → ℝ) (x : G) :
    f x ^ 2 ≤ constantSq * ∑ χ : AddChar G ℂ, (weight (S.mode χ) * ‖coeff f χ‖)^2 := by
  classical
  have hw : (∑ χ : AddChar G ℂ, (weight (S.mode χ))⁻¹ ^ 2) ≤ constantSq := by
    have H := weight_summable.sum_le_tsum (univ.image S.mode) (fun _ _ => sq_nonneg _)
    rw [sum_image S.inj.injOn] at H
    exact H
  have hn : |f x| ≤ ∑ χ : AddChar G ℂ, ‖coeff f χ‖ := by
    have H := norm_sum_le univ (fun χ : AddChar G ℂ => coeff f χ * χ x)
    rw [inversion] at H
    simpa only [Complex.norm_real, Real.norm_eq_abs, norm_mul, AddChar.norm_apply,
      mul_one] using H
  have H := sum_mul_sq_le_sq_mul_sq univ (fun χ : AddChar G ℂ => (weight (S.mode χ))⁻¹)
    (fun χ => weight (S.mode χ) * ‖coeff f χ‖)
  have he (χ : AddChar G ℂ) : (weight (S.mode χ))⁻¹ *
      (weight (S.mode χ) * ‖coeff f χ‖) = ‖coeff f χ‖ :=
    inv_mul_cancel_left₀ (weight_pos _).ne' _
  simp only [he] at H
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hn 2).trans
    (H.trans (mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _)))

private theorem four_squares (a b c d : ℝ) :
    (4 * (a + (b + c + d))) ^ 2 ≤ 64 * (a^2 + (b^2 + c^2 + d^2)) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem mode_energy (S : Spectrum h t) (hh : 0 < h) (f : G → ℝ) (χ : AddChar G ℂ) :
    (weight (S.mode χ) * ‖coeff f χ‖)^2 ≤
      64 * (‖coeff f χ‖^2 + ∑ i, ‖coeff (dp h (t i) (dp h (t i) f)) χ‖^2) := by
  refine (pow_le_pow_left₀ (mul_nonneg (weight_pos _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (chord_comparison hh _ (S.box χ)) (norm_nonneg _)) 2).trans ?_
  simp only [coeff_two, multiplier S hh, chordWeight, mul_assoc, add_mul, one_mul,
    Fin.sum_univ_three]
  exact four_squares _ _ _ _

/-- Only three pure second differences and the undifferentiated field are
needed. The numerical constant is independent of every mesh dimension. -/
theorem physical_embedding (S : Spectrum h t) (hh : 0 < h) (f : G → ℝ) (x : G) :
    f x ^ 2 ≤ constantSq * (64 * (meanSq f + ∑ i, meanSq (dp h (t i) (dp h (t i) f)))) := by
  refine (pointwise_spectral S f x).trans (mul_le_mul_of_nonneg_left ?_ constant_nonneg)
  refine (sum_le_sum (s := univ) (fun χ _ => mode_energy S hh f χ)).trans ?_
  rw [← mul_sum, sum_add_distrib, parseval, sum_comm]
  simp only [parseval, le_refl]

theorem sup_of_jets (S : Spectrum h t) (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m)
    {f : G → ℝ} {A : ℝ} (H : L2Jets h t m f A) :
    SupJets h t (m - 2) f (256 * constantSq * A) := by
  intro α hα x
  have hb (i : Fin 3) : meanSq (dp h (t i) (dp h (t i) (word h t α f))) ≤ A := by
    have H' := H (α ++ [i, i]) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [word_append] at H'
    exact H'
  have H₀ := H α (by omega)
  have H₂ := sum_le_sum (s := univ) (fun i _ => hb i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H₂
  refine (physical_embedding S hh (word h t α f) x).trans ?_
  have he := mul_le_mul_of_nonneg_left (add_le_add H₀ H₂) constant_nonneg
  push_cast at he
  linarith

theorem row_from_jets (S : Spectrum h t) (hh : 0 < h) {m : ℕ} (hm : 4 ≤ m)
    (α : List (Fin 3)) (hα : α.length ≤ m) (i : Fin 3)
    {J : Type*} [Fintype J] (q p : J → G) (c z : J → G → ℝ) {Af Au : ℝ}
    (hc : ∀ j, L2Jets h t (m + 1) (c j) Af) (hz : ∀ j, L2Jets h t m (z j) Au) :
    meanSq (dp h (t i) (word h t α (row q p c z) -
      row q p c (fun j => word h t α (z j)))) ≤
      (Fintype.card J : ℝ)^2 * (4 ^ (α.length + 1) * (512 * constantSq * Af * Au)) := by
  have pc (j : J) : SupJets h t (m - 2) (c j) (256 * constantSq * Af) :=
    sup_of_jets S hh (by omega : 2 ≤ m)
      (fun β hβ => hc j β (hβ.trans (Nat.le_succ _)))
  have pz (j : J) := sup_of_jets S hh (by omega : 2 ≤ m) (hz j)
  refine (row_commutator hm α hα i q p c z hc hz pc pz).trans ?_
  exact le_of_eq (by ring)

abbrev Torus (L : ℕ) := Fin 3 → ZMod L

def axis (L : ℕ) (i : Fin 3) : Torus L := Pi.single i 1

def step (L : ℕ) : ℝ := 2 * Real.pi / L

variable (L : ℕ) [NeZero L]

theorem step_pos : 0 < step L := by
  unfold step
  exact div_pos (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))

theorem axis_ext (χ ψ : AddChar (Torus L) ℂ)
    (H : ∀ i, χ (axis L i) = ψ (axis L i)) : χ = ψ := by
  apply AddChar.ext
  intro x
  have he (i : Fin 3) : Pi.single i (x i) = (x i).val • axis L i := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [axis, Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
    · simp [axis, Pi.single_eq_of_ne hj]
  have hx : x = ∑ i, (x i).val • axis L i := by
    simp only [← he, univ_sum_single]
  rw [hx, Fin.sum_univ_three]
  simp only [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, H]

theorem phase_number (χ : AddChar (Torus L) ℂ) (i : Fin 3) :
    ∃ k : ℤ, |((k : ℝ) * step L) / 2| ≤ Real.pi / 2 ∧
      χ (axis L i) = Complex.exp (Complex.I * ↑((k : ℝ) * step L)) := by
  let z := χ (axis L i)
  have he : Complex.exp (↑z.arg * Complex.I) = z := by
    simpa only [z, AddChar.norm_apply, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I z
  have hp : Complex.exp ((L : ℂ) * (↑z.arg * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, he]
    have hv : L • axis L i = 0 := by
      funext j
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
    unfold z
    rw [← AddChar.map_nsmul_eq_pow, hv, AddChar.map_zero_eq_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hp
  have hr : (L : ℝ) * z.arg = (k : ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    simpa only [mul_assoc] using hk
  have ha : (k : ℝ) * step L = z.arg := by
    unfold step
    rw [← mul_div_assoc, ← hr, mul_div_cancel_left₀]
    exact_mod_cast NeZero.ne L
  refine ⟨k, ?_, ?_⟩
  · rw [ha, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (by norm_num)
  · rw [ha, mul_comm, he]

/-- At the even Nyquist endpoint the argument convention may choose +π.
Its absolute value and every chord bound are unchanged. -/
def torusSpectrum : Spectrum (step L) (axis L) := by
  choose k hk hp using phase_number L
  refine ⟨k, ?_, hk, hp⟩
  intro χ ψ hχ
  apply axis_ext L
  intro i
  rw [hp χ i, hp ψ i, hχ]

theorem torus_sup_of_jets {m : ℕ} (hm : 2 ≤ m)
    {f : Torus L → ℝ} {A : ℝ} (H : L2Jets (step L) (axis L) m f A) :
    SupJets (step L) (axis L) (m - 2) f (256 * constantSq * A) :=
  sup_of_jets (torusSpectrum L) (step_pos L) hm H

/-- A direct grid estimate without pointwise hypotheses. The number of
stencil entries is independent of L. -/
theorem torus_row_from_jets {m : ℕ} (hm : 4 ≤ m)
    (α : List (Fin 3)) (hα : α.length ≤ m) (i : Fin 3)
    {J : Type*} [Fintype J] (q p : J → Torus L) (c z : J → Torus L → ℝ) {Af Au : ℝ}
    (hc : ∀ j, L2Jets (step L) (axis L) (m + 1) (c j) Af)
    (hz : ∀ j, L2Jets (step L) (axis L) m (z j) Au) :
    meanSq (dp (step L) (axis L i) (word (step L) (axis L) α (row q p c z) -
      row q p c (fun j => word (step L) (axis L) α (z j)))) ≤
      (Fintype.card J : ℝ)^2 * (4 ^ (α.length + 1) * (512 * constantSq * Af * Au)) :=
  row_from_jets (torusSpectrum L) (step_pos L) hm α hα i q p c z hc hz

#print axioms torus_row_from_jets
#print axioms inversion
#print axioms parseval
#print axioms physical_embedding
#print axioms row_from_jets
#print axioms torus_sup_of_jets

end Repair.ProductWords
