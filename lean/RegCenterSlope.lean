import RegReverseSlope

/-! The symmetric spatial slope uses the same fixed numerical path.
Positive and negative signed observation profiles cancel to first order. -/
noncomputable section
namespace EMKG.Full.Selector
open Set PositiveStep Relative
open scoped Real ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace Slope
private theorem average_bound {u v : Jet} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖(2:ℝ)⁻¹ • (u+v)‖ ≤ (a+b)/2 := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith only [norm_add_le u v,hu,hv]

theorem center_error {F : SignedPoint → Axis → Jet} (hf : ContDiff ℝ ∞ F)
    {s : ℝ} (hs : s ≠ 0) (z : SpaceTime) (i : Axis) {D : ℝ}
    (p : ‖diff (diff F) (s,z)‖ ≤ D) (q : ‖diff (diff F) (-s,z)‖ ≤ D) :
    ‖(2:ℝ)⁻¹ • (F (s,z) i + F (-s,z) i) - F (0,z) i‖ ≤ D*s^2 := by
  have hp := congrFun (diff_eq hf hs z) i
  have hq := congrFun (diff_eq hf (neg_ne_zero.mpr hs) z) i
  have dp := congrFun (diff_eq (diff_smooth hf) hs z) i
  have dq := congrFun (diff_eq (diff_smooth hf) (neg_ne_zero.mpr hs) z) i
  simp only [Pi.sub_apply,Pi.smul_apply] at hp hq dp dq
  have eq : (2:ℝ)⁻¹ • (F (s,z) i + F (-s,z) i) - F (0,z) i =
      (s^2) • ((2:ℝ)⁻¹ • (diff (diff F) (s,z) i + diff (diff F) (-s,z) i)) := by
    rw [sub_eq_iff_eq_add.mp hp,sub_eq_iff_eq_add.mp hq,sub_eq_iff_eq_add.mp dp,sub_eq_iff_eq_add.mp dq]
    module
  have bd := average_bound ((norm_le_pi_norm _ i).trans p) ((norm_le_pi_norm _ i).trans q)
  rw [eq,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (bd.trans_eq (by ring)) (sq_nonneg _)

theorem sample_center (T : ℝ) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} {t : ℝ}, t ∈ Icc 0 T →
      ∀ i j, ‖centeredSlope n (samplePhase f n t) i j - continuumSlope f t i (location n j)‖ ≤
        D*spacing n^2 := by
  have sm := smooth f hf
  obtain ⟨D,hD⟩ := (compact T).exists_bound_of_continuousOn
    (diff_smooth (diff_smooth sm)).continuous.continuousOn
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro n t ht i j
  obtain ⟨p,q⟩ := sampled T ht n j
  have h := center_error sm (width n).1.ne' (t,location n j) i
    ((hD _ p).trans (le_max_left D 0)) ((hD _ q).trans (le_max_left D 0))
  rw [at_pos f hf pf,at_neg f hf pf,at_zero] at h
  exact h

theorem centered_norm {x v : Jet} {y w : Jet} :
    ‖(2:ℝ)⁻¹ • (x + reflectJet y) - (2:ℝ)⁻¹ • (v + reflectJet w)‖ ≤
      (‖x-v‖+‖y-w‖)/2 := by
  rw [← smul_sub,add_sub_add_comm,← map_sub]
  exact average_bound le_rfl (reflectJet_norm _).le

end Slope
#print axioms Slope.sample_center
end EMKG.Full.Selector
