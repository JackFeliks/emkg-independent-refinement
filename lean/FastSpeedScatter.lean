import FastSpeedGrad

/-! Local estimates for a single scatter, in the unscaled configuration
variables and the signed mesh times the momenta. -/
noncomputable section
namespace EMKG.Full.Length
open Relative
open Repair.Midpoint.Gauge (Shifts turn step)
open Repair.JetVariation (Commuting)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace ScatterEstimate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s B C : ℝ}

omit [NormedSpace ℝ E] in
private theorem small {v : E} (hs : |s| ≤ 1) (hv : ‖v‖ ≤ B) :
    |s| * ‖v‖ ≤ B :=
  (mul_le_of_le_one_left (norm_nonneg _) hs).trans hv

omit [NormedSpace ℝ E] in
private theorem plus {u v : E} (hu : |s| * ‖u‖ ≤ B) (hv : |s| * ‖v‖ ≤ C) :
    |s| * ‖u + v‖ ≤ B + C := by
  apply (mul_le_mul_of_nonneg_left (norm_add_le u v) (abs_nonneg s)).trans
  rw [mul_add]
  exact add_le_add hu hv

omit [NormedSpace ℝ E] in
private theorem star {u : E} {v : Axis → E} (hs : |s| ≤ 1) (hu : ‖u‖ ≤ B)
    (hv : ∀ i, |s| * ‖v i‖ ≤ C) : |s| * ‖-(u + ∑ i, v i)‖ ≤ B + 3*C := by
  rw [norm_neg]
  refine plus (small hs hu) ?_
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg s)).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => hv i)).trans
  simp [Axis]

private theorem diff {u v : E} (hs : s ≠ 0) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    |s| * ‖s⁻¹ • (u - v)‖ ≤ 2*B := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hs),
    one_mul,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

private theorem half {u : E} (hs : s ≠ 0) (hu : ‖u‖ ≤ B) :
    |s| * ‖(2*s)⁻¹ • u‖ ≤ B/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hs),one_mul,
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hu (by norm_num)

private theorem grav {a b u v w : E} (hs : s ≠ 0)
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    |s| * ‖(2*s)⁻¹ • (a - b) + (2*s)⁻¹ • (u + v - (2 : ℝ) • w)‖ ≤ 3*B := by
  have hw' : ‖(2:ℝ) • w‖ ≤ 2*B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  have ab := (norm_sub_le _ _).trans (add_le_add ha hb)
  have uv := (norm_add_le _ _).trans (add_le_add hu hv)
  have uvw := (norm_sub_le _ _).trans (add_le_add uv hw')
  apply (plus (half hs ab) (half hs uvw)).trans
  linarith

end ScatterEstimate

open ScatterEstimate

theorem scatter_speed {G : Type} (T : Shifts G) (h : ℝ) (σ : Bool) (g : G → OJet)
    (B : ℝ) (sh : |h| ≤ 1) (hh : h ≠ 0) (hg : ∀ i, ‖g i‖ ≤ B) (x : G) :
    let a := scatter T h σ g x
    ‖a.1.1‖ ≤ B ∧ (∀ j, |a.2.1.1 j| ≤ B) ∧ ‖a.2.1.2‖ ≤ B ∧
    |h| * ‖a.1.2‖ ≤ 10*B ∧ (∀ j, |h| * |a.2.2.1 j| ≤ 13*B) ∧
    |h| * ‖a.2.2.2‖ ≤ 10*B := by
  have abs_step : |step h σ| = |h| := by cases σ <;> simp [step]
  have hs : |step h σ| ≤ 1 := abs_step.trans_le sh
  have nz : step h σ ≠ 0 := abs_ne_zero.mp (abs_step ▸ abs_ne_zero.mpr hh)
  have gravB i := (norm_prod_le_iff.mp (hg i)).1
  have X i := (norm_prod_le_iff.mp (gravB i)).1
  have P i := (norm_prod_le_iff.mp (norm_prod_le_iff.mp (gravB i)).2).1
  have YZ i := norm_prod_le_iff.mp (norm_prod_le_iff.mp (norm_prod_le_iff.mp (gravB i)).2).2
  have Y i j := (norm_le_pi_norm _ j).trans (YZ i).1
  have Z i j := (norm_le_pi_norm _ j).trans (YZ i).2
  have matter i := norm_prod_le_iff.mp (norm_prod_le_iff.mp (hg i)).2
  have vertex i := norm_prod_le_iff.mp (matter i).1
  have edges i := norm_prod_le_iff.mp (matter i).2
  have A i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edges i).1).1
  have E i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (edges i).1).2
  have tail i := norm_prod_le_iff.mp (edges i).2
  have shift i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (tail i).1).1
  have grad i j := (norm_le_pi_norm _ j).trans (norm_prod_le_iff.mp (tail i).1).2
  have curl i j k := (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans (tail i).2)
  have skew i j k : ‖(g i).2.2.2.2 j k - (g i).2.2.2.2 k j‖ ≤ 2*B := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (curl i j k) (curl i k j))
  dsimp only [scatter]
  rw [← abs_step]
  refine ⟨P x,fun j => ?_,(vertex x).2,?_,fun j => ?_,?_⟩
  · exact (Real.norm_eq_abs _).symm.trans_le (E (outTail T σ j x) j)
  · apply le_trans (b := B + 3*(3*B)) _ (by linarith)
    apply star hs (X x)
    intro i
    exact grav nz (Y _ i) (Y _ i) (Z _ i) (Z _ i) (Z _ i)
  · rw [← Real.norm_eq_abs]
    apply le_trans (b := B + 3*(2*(2*B))) _ (by linarith)
    apply star hs (A _ j)
    intro i
    exact diff nz (skew _ i j) (skew _ i j)
  · apply le_trans (b := B + 3*(B + 2*B)) _ (by linarith)
    apply star hs (vertex x).1
    intro i
    exact plus (small hs (shift _ i)) (diff nz (grad _ i) (grad _ i))

#print axioms scatter_speed
end EMKG.Full.Length
