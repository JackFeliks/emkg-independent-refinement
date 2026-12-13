import EdgeStep
import SymBase

/-! Initial transfer to the common reference and recovery of edge control
from a cubic RMS bound for the translated error. The final slope increment
can be fixed before the cubic constant is known. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Filter PositiveStep Selector
open Repair.ProductWords (axis)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem seed_transfer {n : ℕ} {C P : ℝ} {x v u : Phase (Grid n)}
    (h : ∀ i, observedRms (moves n) (spacing n) (Selector.translate (axis (n+1) i)
      (x-u) - (x-u)) ≤ C * spacing n ^ 3)
    (init : ∀ j, ‖J (moves n) (spacing n) j (v-u)‖ ≤ P * spacing n ^ 3) :
    ∀ i, observedRms (moves n) (spacing n) (Selector.translate (axis (n+1) i)
      (x-v) - (x-v)) ≤ (C+2*P) * spacing n ^ 3 := by
  intro i
  let d := axis (n+1) i
  have H (j : Grid n) :
      ‖J (moves n) (spacing n) j ((v-u) - Selector.translate d (v-u))‖ ≤
        P * spacing n ^ 3 + P * spacing n ^ 3 := by
    rw [map_sub,translate_J]
    exact (norm_sub_le _ _).trans (add_le_add (init j) (init _))
  have B : observedRms (moves n) (spacing n) ((v-u) - Selector.translate d (v-u)) ≤
      P * spacing n ^ 3 + P * spacing n ^ 3 := by
    apply (observed_sq_iff _ _ _ ((norm_nonneg _).trans (H 0))).mpr
    have H' := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (H j) 2
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card (Grid n) : ℝ)] at H'
    exact H'
  rw [show Selector.translate (axis (n+1) i) (x-v) - (x-v) =
    (Selector.translate (axis (n+1) i) (x-u) - (x-u)) +
    ((v-u) - Selector.translate d (v-u)) by unfold d; simp only [map_sub]; abel]
  exact (observed_add (h i) B).trans_eq (by ring)

theorem edges_of_cubic (D : ℝ) :
    ∀ᶠ n in atTop, ∀ {C : ℝ} {x v : Phase (Grid n)},
    (∀ i, observedRms (moves n) (spacing n) (Selector.translate (axis (n+1) i)
      (x-v) - (x-v)) ≤ D * spacing n ^ 3) →
    EdgeRegular (moves n) (spacing n) C v → EdgeRegular (moves n) (spacing n) (C+1) x := by
  filter_upwards [(pointDiameter_zero (D/2)).eventually_lt_const zero_lt_one] with n small
  intro C x v h edge i j
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  have H := observed_scale (h i) (inv_nonneg.mpr hh.le)
  have H' := observed_point (C := D/2) (H.trans_eq (by field_simp)) j
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),
    inv_mul_le_iff₀ hh,map_sub,translate_J,add_comm (axis (n+1) i) j] at H'
  let W := J (moves n) (spacing n)
  let t := moves n i j
  have B : ‖W t (x-v) - W j (x-v)‖ ≤ spacing n :=
    H'.trans (mul_le_of_le_one_right hh.le small.le)
  change ‖W t x - W j x‖ ≤ _
  rw [show W t x - W j x = (W t v - W j v) + (W t (x-v) - W j (x-v)) by
    simp only [map_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add (edge i j) B).trans_eq (by ring))

#print axioms seed_transfer
#print axioms edges_of_cubic
end EMKG.Full.Geometry.Charged.Jets.Cauchy
