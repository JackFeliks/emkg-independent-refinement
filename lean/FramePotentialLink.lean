import FramePotential

/-! The difference between ordinary and covariant spatial generators
is controlled by the absolute Gauss mean, even between time nodes. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open PreQ Metric ConstraintContact Cauchy

private theorem gauss_summed {n : ℕ} (e : ℝ) (y : Phase (Grid n))
    (w : Grid n → ℝ) {R : ℝ} (hw : ∀ x, |w x| ≤ R) :
    |spacing n^3 * PreQ.gaussSum (moves n) (spacing n) e w y| ≤
      ((2*π)^3 * R) * gaussMean e y := by
  rw [abs_mul,abs_of_pos (pow_pos (dh n) _),PreQ.gaussSum,gaussMean]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_pos (dh n) 3).le).trans ?_
  calc
    _ ≤ spacing n^3 * ∑ x, R * |rawGauss e y x| := by
      apply mul_le_mul_of_nonneg_left _ (pow_pos (dh n) _).le
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)
    _ = _ := by
      rw [← mul_sum,← grid_volume n]
      have h : (Fintype.card (Grid n) : ℝ) ≠ 0 := by positivity
      field_simp

private theorem bounded_test {l : Scalar} (L : Test l) (τ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, |l (t,x)| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f:=l) (s:=Icc 0 τ ×ˢ cube) L.left.continuous.continuousOn
  exact ⟨|B|, abs_nonneg _,fun t ht x hx =>
    (hB (t,x) ⟨ht,hx⟩).trans (le_abs_self _)⟩

theorem frame_gg (e : ℝ) {l : Scalar} (L : Test l) (τ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n),
      |spacing n^3 * ggGen e l n t y| ≤ A * gaussMean e y := by
  obtain ⟨B,hB,bnd⟩ := bounded_test L τ
  exact ⟨(2*π)^3*B,by positivity,fun n t ht y =>
    gauss_summed e y (fun x => l (t,location n x))
      (fun x => bnd t ht _ (location_box n x))⟩

private theorem sine_pair (e h a b R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |(Real.sin (e*h*a) + Real.sin (e*h*b)) / (2*e*h)| ≤ R := by
  by_cases z : 2*e*h = 0
  · rw [z,div_zero,abs_zero]
    exact (abs_nonneg _).trans ha
  rw [abs_div,div_le_iff₀ (abs_pos.mpr z)]
  refine (abs_add_le _ _).trans ((add_le_add Real.abs_sin_le_abs Real.abs_sin_le_abs).trans ?_)
  rw [abs_mul,abs_mul (e*h) b,show 2*e*h = 2*(e*h) by ring,abs_mul 2,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans_eq (by ring)

private theorem link_slot {n : ℕ} {U : Region} {y : Phase (Grid n)}
    (inside : Inside (moves n) (spacing n) U y) (i : Axis) (x : Grid n) :
    |y.2.1.1 i x| ≤ U.R := by
  let j := slots (base (spacing n)) (J (moves n) (spacing n)) y x
  have high : ‖j‖ ≤ U.R := U.size _ (inside x)
  have low : ‖j.2.2.2.1.1.1‖ ≤ U.R :=
    (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_fst_le _).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans high)))))
  rw [show j = _ from slots_eq _ _ _ _] at low
  exact (norm_le_pi_norm _ i).trans low

theorem frame_dd_gap (κ e μ : ℝ) {b : Axis → Scalar} (B : ∀ i, Test (b i))
    (U : Region) (τ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n),
      Inside (moves n) (spacing n) U y →
      |spacing n^3 * (ddGen κ e μ B n t y - ccGen κ e μ B n t y)| ≤ A * gaussMean e y := by
  choose D hD bounds using fun i => bounded_test (B i) τ
  have hR := U.hr
  refine ⟨(2*π)^3*(∑ i, D i * U.R),mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (hD i) hR),?_⟩
  intro n t ht y inside
  rw [ddGen,shiftD,sub_right_comm,sub_self,zero_sub,mul_neg,abs_neg]
  refine gauss_summed e y (link e b n t y) ?_
  intro x
  unfold link
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (bounds i t ht _ (location_box n x))
    (sine_pair _ _ _ _ _ (link_slot inside i x) (link_slot inside i _))
    (abs_nonneg _) (hD i)

#print axioms frame_gg
#print axioms frame_dd_gap
end EMKG.Full.Algebra
