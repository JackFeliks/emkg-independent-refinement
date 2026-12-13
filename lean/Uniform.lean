import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Mesh-independent Fourier estimates in dimension three

The finite box is arbitrary and the weights use the Euclidean length of
integer triples. The coefficient estimate does not require Parseval.
Identification with grid Sobolev energies requires Fourier inversion and
a uniform bound for the weighted spectral energy.
-/

noncomputable section
namespace Repair.Uniform
open Module

abbrev Mode := Fin 3 → ℤ
abbrev lattice := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

def embed (k : Mode) : lattice :=
  ⟨fun i => (k i : ℝ), by
    apply ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨k i, by simp⟩⟩

theorem embed_injective : Function.Injective embed := by
  intro k j h
  funext i
  have e : (k i : ℝ) = (j i : ℝ) :=
    congrArg (fun x : lattice => x.val i) h
  exact_mod_cast e

def radiusSq (k : Mode) : ℝ := ∑ i, (k i : ℝ) ^ 2
def weight (k : Mode) := 1 + radiusSq k

theorem radius_nonneg (k : Mode) : 0 ≤ radiusSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_pos (k : Mode) : 0 < weight k := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (radius_nonneg k)

theorem lattice_bound (k : Mode) : ‖embed k‖ ^ 2 ≤ radiusSq k := by
  have h : ‖(embed k).val‖ ≤ Real.sqrt (radiusSq k) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    change ‖(k i : ℝ)‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Real.le_sqrt (norm_nonneg _) (radius_nonneg k)).mp h

theorem weight_summable : Summable (fun k : Mode => (weight k)⁻¹ ^ 2) := by
  have hr : Module.finrank ℤ lattice < 4 := by
    rw [Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin 3)).restrictScalars ℤ)]
    simp
  have hs := (ZLattice.summable_norm_pow_inv lattice 4 hr).comp_injective embed_injective
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
  have hn : embed k ≠ 0 := by
    intro h
    apply hk
    apply embed_injective
    rw [h]
    apply Subtype.ext
    funext i
    simp [embed]
  have hp := norm_pos_iff.mpr hn
  have hw := weight_pos k
  have hle : ‖embed k‖ ^ 2 ≤ weight k := (lattice_bound k).trans (by unfold weight; linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (weight k)⁻¹ ^ 2 ≤ ‖embed k‖⁻¹ ^ 4
  calc
    _ ≤ (‖embed k‖ ^ 2)⁻¹ ^ 2 := by gcongr
    _ = _ := by ring

def constantSq := ∑' k : Mode, (weight k)⁻¹ ^ 2

theorem constant_nonneg : 0 ≤ constantSq := tsum_nonneg fun _ => sq_nonneg _

theorem box_bound (s : Finset Mode) (a : Mode → ℝ) :
    (∑ k ∈ s, a k) ^ 2 ≤ constantSq * ∑ k ∈ s, (weight k * a k) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => (weight k)⁻¹)
    (fun k => weight k * a k)
  have he (k : Mode) : (weight k)⁻¹ * (weight k * a k) = a k :=
    inv_mul_cancel_left₀ (weight_pos k).ne' _
  simp only [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (weight_summable.sum_le_tsum s (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The phases may include a frequency-dependent sample offset. -/
theorem embedding (s : Finset Mode) (a phase : Mode → ℂ)
    (hp : ∀ k ∈ s, ‖phase k‖ = 1) :
    ‖∑ k ∈ s, a k * phase k‖ ≤ Real.sqrt constantSq *
      Real.sqrt (∑ k ∈ s, (weight k * ‖a k‖) ^ 2) := by
  rw [← Real.sqrt_mul constant_nonneg]
  refine (norm_sum_le _ _).trans ?_
  have h : ∑ k ∈ s, ‖a k * phase k‖ = ∑ k ∈ s, ‖a k‖ := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [norm_mul, hp k hk, mul_one]
  rw [h]
  exact Real.le_sqrt_of_sq_le (box_bound s (fun k => ‖a k‖))

def chord (h x : ℝ) := 2 * |Real.sin (x * h / 2)| / h

theorem chord_bounds {h x : ℝ} (hh : 0 < h) (hx : |x * h / 2| ≤ Real.pi / 2) :
    2 / Real.pi * |x| ≤ chord h x ∧ chord h x ≤ |x| := by
  have hl := Real.mul_abs_le_abs_sin hx
  have hu := Real.abs_sin_le_abs (x := x * h / 2)
  rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hl hu
  unfold chord
  constructor
  · rw [le_div_iff₀ hh]
    linarith
  · rw [div_le_iff₀ hh]
    linarith

def lengthWeight (k : Mode) := 1 + Real.sqrt (radiusSq k)

theorem weight_le (k : Mode) : weight k ≤ lengthWeight k ^ 2 := by
  unfold weight lengthWeight
  nlinarith [Real.sq_sqrt (radius_nonneg k), Real.sqrt_nonneg (radiusSq k)]

def tailTerm (L : ℝ) (r : ℕ) (a : Mode → ℂ) (k : Mode) :=
  if L ^ 2 / 4 ≤ radiusSq k then lengthWeight k ^ r * ‖a k‖ else 0

def spectralTerm (r : ℕ) (a : Mode → ℂ) (k : Mode) :=
  (lengthWeight k ^ (r + 4) * ‖a k‖) ^ 2

theorem tail_nonneg (L : ℝ) (r : ℕ) (a : Mode → ℂ) (k : Mode) :
    0 ≤ tailTerm L r a k := by
  unfold tailTerm lengthWeight
  split <;> positivity

theorem tail_cost (L : ℝ) (r : ℕ) (a : Mode → ℂ) (k : Mode) :
    (weight k * (L ^ 2 / 4 * tailTerm L r a k)) ^ 2 ≤ spectralTerm r a k := by
  have hw := weight_pos k
  have ht : 0 < lengthWeight k := by unfold lengthWeight; positivity
  unfold tailTerm spectralTerm
  split
  next h =>
    have h₁ := weight_le k
    have h₂ : L ^ 2 / 4 ≤ lengthWeight k ^ 2 :=
      h.trans ((show radiusSq k ≤ weight k by unfold weight; linarith).trans h₁)
    have h₃ : weight k * (L ^ 2 / 4) ≤ lengthWeight k ^ 2 * lengthWeight k ^ 2 := by
      gcongr
    have h₄ := mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ lengthWeight k ^ r * ‖a k‖ by positivity)
    rw [pow_add]
    apply pow_le_pow_left₀ (by positivity)
    convert h₄ using 1 <;> ring
  next => simp [sq_nonneg]

/-- An infinite weighted Fourier tail, with an explicit inverse-square
factor. The sole regularity hypothesis is summability of the H^(r+4)
spectral energy, in the equivalent weight 1 + Euclidean length. -/
theorem reconstruction_tail (L : ℝ) (hL : 0 < L) (r : ℕ) (a : Mode → ℂ)
    (hs : Summable (spectralTerm r a)) :
    Summable (tailTerm L r a) ∧
    (∑' k, tailTerm L r a k) ≤ 4 / L ^ 2 *
      (Real.sqrt constantSq * Real.sqrt (∑' k, spectralTerm r a k)) := by
  have hb (s : Finset Mode) : (∑ k ∈ s, tailTerm L r a k) ≤ 4 / L ^ 2 *
      (Real.sqrt constantSq * Real.sqrt (∑' k, spectralTerm r a k)) := by
    have hx := box_bound s (fun k => L ^ 2 / 4 * tailTerm L r a k)
    rw [← Finset.mul_sum] at hx
    have hy := (Finset.sum_le_sum (s := s) (fun k _ => tail_cost L r a k)).trans
      (hs.sum_le_tsum s (fun _ _ => sq_nonneg _))
    have hz := Real.le_sqrt_of_sq_le
      (hx.trans (mul_le_mul_of_nonneg_left hy constant_nonneg))
    rw [Real.sqrt_mul constant_nonneg] at hz
    calc
      _ = 4 / L ^ 2 * (L ^ 2 / 4 * ∑ k ∈ s, tailTerm L r a k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  have ht : Summable (tailTerm L r a) := summable_of_sum_le (tail_nonneg L r a) hb
  exact ⟨ht, ht.tsum_le_of_sum_le hb⟩

def chordWeight (h : ℝ) (k : Mode) := 1 + ∑ i, chord h (k i) ^ 2

theorem chord_comparison {h : ℝ} (hh : 0 < h) (k : Mode)
    (hk : ∀ i, |(k i : ℝ) * h / 2| ≤ Real.pi / 2) :
    weight k ≤ 4 * chordWeight h k := by
  have ht (i : Fin 3) : (k i : ℝ) ^ 2 ≤ 4 * chord h (k i) ^ 2 := by
    have hl := (chord_bounds hh (hk i)).1
    have hp : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    have hg := (mul_le_mul_of_nonneg_right hp (abs_nonneg (k i : ℝ))).trans hl
    have he : |(k i : ℝ)| ≤ 2 * chord h (k i) := by linarith
    have hb := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hb
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [← Finset.mul_sum] at hsum
  unfold weight radiusSq chordWeight
  linarith

/-- Mesh-independent pointwise control directly by the spectral energy
of the one-sided differences. No assumption on the number of modes. -/
theorem chord_embedding {h : ℝ} (hh : 0 < h) (s : Finset Mode)
    (hs : ∀ k ∈ s, ∀ i, |(k i : ℝ) * h / 2| ≤ Real.pi / 2)
    (a phase : Mode → ℂ) (hp : ∀ k ∈ s, ‖phase k‖ = 1) :
    ‖∑ k ∈ s, a k * phase k‖ ≤ 4 * Real.sqrt constantSq *
       Real.sqrt (∑ k ∈ s, (chordWeight h k * ‖a k‖) ^ 2) := by
  refine (embedding s a phase hp).trans ?_
  rw [mul_comm (4 : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos k).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (chord_comparison hh k (hs k hk)) (norm_nonneg _)) 2

#print axioms weight_summable
#print axioms box_bound
#print axioms embedding
#print axioms chord_bounds
#print axioms chord_comparison
#print axioms chord_embedding
#print axioms reconstruction_tail

end Repair.Uniform
