import TorusBase

/-! A mesh-independent vector-valued torus inequality. A norming functional at the
chosen point reduces the estimate to the scalar Fourier inequality. The constant
is independent of the target space. Only the pure forward second differences enter. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Repair.Uniform Repair.ProductWords Repair.OuterIncidence Repair.Matter

private theorem dual_delta (n : ℕ) (i : Axis) (u : Grid n → E) (L : E →L[ℝ] ℝ) :
    dp (step (n+1)) (axis (n+1) i) (L ∘ u) = L ∘ delta n i u := by
  funext x
  simp only [dp,Function.comp_apply,delta,spacing,map_smul,map_sub,moves,Equiv.coe_addRight,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

private theorem dual_mass (n : ℕ) (u : Grid n → E) {L : E →L[ℝ] ℝ} (h : ‖L‖ ≤ 1) :
    meanSq (L ∘ u) ≤ mass n u := by
  unfold meanSq Repair.Energy.mass mass mean
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
  have D : ‖L (u x)‖ ≤ ‖u x‖ :=
    (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  simpa only [Function.comp_apply,Real.norm_eq_abs,sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) D 2

theorem embedding_mass (n : ℕ) (u : Grid n → E) (x : Grid n) :
    ‖u x‖ ^ 2 ≤ constantSq * (64 * (mass n u + ∑ i : Axis, mass n (jet n [i,i] u))) := by
  obtain ⟨L,hL,hx⟩ := exists_dual_vector'' ℝ (u x)
  have D := physical_embedding (torusSpectrum (n+1)) (spacing_pos n) (L ∘ u) x
  simp only [dual_delta] at D
  change L (u x) = ‖u x‖ at hx
  rw [← hx]
  refine D.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (dual_mass n u hL) ?_) (by norm_num)) constant_nonneg)
  exact Finset.sum_le_sum (fun i _ => dual_mass n (jet n [i,i] u) hL)

def embedConstant : ℝ := 1 + 256 * constantSq

theorem embedConstant_pos : 0 < embedConstant := by
  unfold embedConstant
  linarith [constant_nonneg]

theorem embed_bound (n : ℕ) (u : Grid n → E) (B : ℝ) (hB : 0 ≤ B)
    (H : ∀ w : List Axis, w.length ≤ 2 → mass n (jet n w u) ≤ B) (x : Grid n) :
    ‖u x‖^2 ≤ embedConstant * B := by
  have P : mass n u ≤ B := H [] (by decide)
  have Q : ∑ i : Axis, mass n (jet n [i,i] u) ≤ 3 * B := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => H [i,i] (by simp))
  refine (embedding_mass n u x).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add P Q) (by norm_num : (0:ℝ) ≤ 64))
    constant_nonneg).trans ?_
  unfold embedConstant
  linarith

theorem embedding_two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E) (B : ℝ), 0 ≤ B →
      (∀ w : List Axis, w.length ≤ 2 → mass n (jet n w u) ≤ B) → ∀ x, ‖u x‖^2 ≤ C * B :=
  ⟨embedConstant,embedConstant_pos,embed_bound⟩

theorem embedding (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E) (B : ℝ), 0 ≤ B →
      (∀ w : List Axis, w.length ≤ 3 → mass n (jet n w u) ≤ B) → ∀ x, ‖u x‖^2 ≤ C * B :=
  ⟨embedConstant,embedConstant_pos,fun n u B hB H =>
    embed_bound n u B hB (fun w h => H w (h.trans (by decide)))⟩

#print axioms embedding_two
#print axioms embedding
end EMKG.Full.Geometry.Charged.Jets.Torus
