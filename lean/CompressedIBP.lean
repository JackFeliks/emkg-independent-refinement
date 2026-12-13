import Removal
import Young

/-! Three physical Fourier derivatives on the integer lattice with the
symmetric product compressed once. Each weighted coefficient square sum
gives a dimension-independent bound on its derivative commutator. -/

noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 2600000

theorem coordinate_lip (a : Fin 3) (u v : Freq) :
    |((u a : ℤ) : ℝ) - ((v a : ℤ) : ℝ)| ≤ ‖u-v‖ := by
  simpa only [Pi.sub_apply,Int.norm_eq_abs,Int.cast_sub] using norm_le_pi_norm (u-v) a

variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (x : ι → Freq) (Ω : Finset Freq)
  (E : Modes ι H →L[ℝ] Y) (P : Y →L[ℝ] Modes ι H) (S : Y →L[ℝ] Y)
  (B : Fin 3 → Y →L[ℝ] Y) (D : Fin 3 → Modes ι H →L[ℝ] Modes ι H)
  (R : H →L[ℝ] H) (A : Fin 3 → Freq → H →L[ℝ] H)

theorem compressed_ibp (w : Modes ι H) {s : ℕ} {C L : ℝ} (hs : 4 ≤ s)
    (moment : Moment C) (hL : 0 ≤ L)
    (hx : Function.Injective x) (covers : ∀ i j, x i-x j ∈ Ω)
    (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (sym : ∀ a u v, inner ℝ u (S (B a v)) = inner ℝ (S (B a u)) v)
    (cap : ∀ v, ‖R v‖ ≤ ‖v‖) (linear : ∀ a d v, R (A a d v) = A a d (R v))
    (skew : ∀ u v, inner ℝ (R u) v = -inner ℝ u (R v))
    (diag : ∀ a u i, D a u i = ((x i a : ℤ) : ℝ) • R (u i))
    (conv : ∀ a u i, compressedFlux E P S (B a) u i = ∑ j, A a (x i - x j) (u j))
    (budget : ∀ a, Budget s Ω (fun d => ‖A a d‖) L) :
    (∑ a : Fin 3, inner ℝ (compressedFlux E P S (B a) w) (D a w)) ≤
      (3*C*L/2)*‖w‖^2 := by
  have one (a : Fin 3) :
      inner ℝ (compressedFlux E P S (B a) w) (D a w) ≤ (C*L/2)*‖w‖^2 := by
    have coeff : (∑ d ∈ Ω, ‖d‖ * ‖A a d‖) ≤ C*L :=
      (sum_le_sum (s:=Ω) (f:=fun d => ‖d‖ * ‖A a d‖)
        (g:=fun d => (1+‖d‖)*‖A a d‖) fun d _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
        (moment s hs Ω _ L hL (budget a))
    have bound := fourier_ibp x (fun d => (d a : ℝ)) R (A a) (D a)
      (compressedFlux E P S (B a)) Ω w hx covers
      (fun i j => coordinate_lip a (x i) (x j)) cap (linear a) skew (diag a) (conv a)
      (flux_symmetric E P S (B a) adj (sym a))
    exact (le_abs_self _).trans (bound.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right coeff (by norm_num)) (sq_nonneg _)))
  refine (sum_le_sum (fun a _ => one a)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem compressed_ibp_le (w : Modes ι H) {s : ℕ} {C L : ℝ} (hs : 4 ≤ s)
    (moment : Moment C) (hL : 0 ≤ L)
    (hx : Function.Injective x) (covers : ∀ i j, x i-x j ∈ Ω)
    (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (sym : ∀ a u v, inner ℝ u (S (B a v)) = inner ℝ (S (B a u)) v)
    (cap : ∀ v, ‖R v‖ ≤ ‖v‖) (linear : ∀ a d v, R (A a d v) = A a d (R v))
    (skew : ∀ u v, inner ℝ (R u) v = -inner ℝ u (R v))
    (diag : ∀ a u i, D a u i = ((x i a : ℤ) : ℝ) • R (u i))
    (conv : ∀ a u i, compressedFlux E P S (B a) u i = ∑ j, A a (x i - x j) (u j))
    (budget : ∀ a, Budget s Ω (fun d => ‖A a d‖) L) {c : ℝ} (bound : 3*C*L/2 ≤ c) :
    (∑ a : Fin 3, inner ℝ (compressedFlux E P S (B a) w) (D a w)) ≤ c*‖w‖^2 :=
  (compressed_ibp x Ω E P S B D R A w hs moment hL hx covers adj sym cap linear skew diag
    conv budget).trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))

#print axioms coordinate_lip
#print axioms compressed_ibp
#print axioms compressed_ibp_le
end EMKG.Uniform
