import Symplectic
import GradientExtension

/-!
A global auxiliary field for each fixed grid. The chain rule pulls the
extended local covectors back along all observation maps. Their sum gives
the differential of the original Hamiltonian at every point of the region.
Outside the region only boundedness and global Lipschitz continuity are
asserted. These constants may depend on the grid.
-/
noncomputable section
namespace EMKG.Full
open Relative Finset
open Repair.Midpoint.Gauge (Shifts)
open scoped NNReal
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

private theorem pull_differential {E P ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (d : E → ℝ) (o : E) (A : ι → P →L[ℝ] E) (S : Set E)
    {C : ℝ} (ctrl : Control d S C) (f : E → E →L[ℝ] ℝ) {K B : ℝ≥0}
    (hf : LipschitzWith K f) (hb : ∀ j, ‖f j‖ ≤ (B : ℝ)) (he : ∀ j ∈ S, f j = grad d j) :
    ∃ (p : P → P →L[ℝ] ℝ) (K' B' : ℝ≥0), LipschitzWith K' p ∧
      (∀ y, ‖p y‖ ≤ (B' : ℝ)) ∧ ∀ y, (∀ i, slots o A y i ∈ S) → ∀ w : P,
        HasDerivAt (fun s : ℝ => energy d o A (y + s • w)) (p y w) 0 := by
  let p := fun y : P => ∑ i, (f (slots o A y i)).comp (A i)
  refine ⟨p, ∑ i, K * ‖A i‖₊ * ‖A i‖₊, ∑ i, B * ‖A i‖₊, ?_, ?_, ?_⟩
  · apply lipschitzWith_iff_norm_sub_le.mpr
    intro y z
    unfold p
    rw [← sum_sub_distrib, NNReal.coe_sum, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [← ContinuousLinearMap.sub_comp, NNReal.coe_mul, NNReal.coe_mul, coe_nnnorm]
    have hdiff := lipschitzWith_iff_norm_sub_le.mp hf (slots o A y i) (slots o A z i)
    simp only [slots, add_sub_add_left_eq_sub] at hdiff
    rw [← map_sub] at hdiff
    have h₁ := hdiff.trans (mul_le_mul_of_nonneg_left ((A i).le_opNorm (y - z)) K.coe_nonneg)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans_eq (by ring)
  · intro y
    rw [NNReal.coe_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i _
    rw [NNReal.coe_mul, coe_nnnorm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  · intro y hy w
    have hm : p y w = work d o A y w := by
      unfold p work
      rw [_root_.sum_apply]
      apply sum_congr rfl
      intro i _
      rw [he _ (hy i)]
      rfl
    have hw : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y
    rw [hm]
    have hder := energy_d d o A hw ctrl (by simpa using hy)
    simpa only [zero_smul, add_zero] using hder

variable {G : Type} [Fintype G]

/-- Auxiliary globally Lipschitz vector field agreeing exactly with the
canonical equations wherever all observed jets belong to U. -/
theorem extended_field (T : Shifts G) (h κ e μ : ℝ) (U : Region)
    (hh : h ≠ 0) (he : e ≠ 0) :
    ∃ (F : Phase G → Phase G) (K B : ℝ≥0), LipschitzWith K F ∧
      (∀ y, ‖F y‖ ≤ (B : ℝ)) ∧ ∀ y, Inside T h U y → ∀ a,
        Canonical (H T h κ e μ) omega y a ↔ a = F y := by
  obtain ⟨f, K, B, hf, hb, hmatch⟩ := extend_gradient U κ e μ
  obtain ⟨C, ctrl⟩ := uniform_control κ e μ U.S U.hc U.hv U.hs
  obtain ⟨p, k, b, hp, hpB, hd⟩ := pull_differential (density κ e μ) (base h) (J T h)
    U.S ctrl f hf hb hmatch
  let R := raiseOmega (G := G)
  refine ⟨R ∘ p, ‖R‖₊ * k, ‖R‖₊ * b, R.lipschitz.comp hp, ?_, ?_⟩
  · intro y
    rw [NNReal.coe_mul, coe_nnnorm]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hpB y) (norm_nonneg _))
  · intro y hy a
    rw [H_eq T h κ e μ hh he]
    constructor
    · intro ha
      apply raise_unique (p y) a
      intro w
      exact (ha w).unique (hd y hy w)
    · intro ha w
      rw [ha, Function.comp_apply]
      change HasDerivAt _ (omega (raiseOmega (p y)) w) _
      rw [omega_raise]
      exact hd y hy w

#print axioms extended_field
end EMKG.Full
