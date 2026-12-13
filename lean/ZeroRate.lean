import ZeroScale
import TimeJetMixed

/-! Pull back the formal evolution equation along the time dilation.
Only order n+1 contact is needed for the estimate at order n. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1500000

section Rate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem scaled_rate_finite {u H : SpaceTime → V} (hu : ContDiff ℝ ∞ u)
    (hH : ContDiff ℝ ∞ H) {n : ℕ} (h : Contact (n+1) (dt u) H)
    {a : ℝ} (ha : 0 < a) (y : Spatial) :
    ‖iteratedFDeriv ℝ n (fun w => fderiv ℝ (u ∘ dilate a) w Taxis) (Xinc y)‖ =
      a * ‖iteratedFDeriv ℝ n (H ∘ dilate a) (Xinc y)‖ := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  have S := smooth_dt hu
  have E := full_contact_finite S hH h y
  have K : ContDiffAt ℝ n (dt u ∘ dilate a) (Xinc y) :=
    ((S.comp (dilate a).contDiff).of_le hn).contDiffAt
  rw [dilate_time hu a]
  change ‖iteratedFDeriv ℝ n (a • (dt u ∘ dilate a)) (Xinc y)‖ = _
  rw [iteratedFDeriv_const_smul_apply K,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    (dilate a).iteratedFDeriv_comp_right S (Xinc y) hn,
    (dilate a).iteratedFDeriv_comp_right hH (Xinc y) hn,dilate_Xinc,E]

theorem scaled_rate {u H : SpaceTime → V} (hu : ContDiff ℝ ∞ u)
    (hH : ContDiff ℝ ∞ H) (h : ∀ n, Contact n (dt u) H)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (y : Spatial) :
    ‖iteratedFDeriv ℝ n (fun w => fderiv ℝ (u ∘ dilate a) w Taxis) (Xinc y)‖ =
      a * ‖iteratedFDeriv ℝ n (H ∘ dilate a) (Xinc y)‖ :=
  scaled_rate_finite hu hH (h (n+1)) ha y

end Rate

theorem fst_bound {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u : SpaceTime → U × V}
    (hu : ContDiff ℝ ∞ u) (n : ℕ) (z : SpaceTime) :
    ‖iteratedFDeriv ℝ n (fun w => (u w).1) z‖ ≤ ‖iteratedFDeriv ℝ n u z‖ := by
  have hn : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (n : ℕ∞) ≤ ⊤ from le_top)
  let L := ContinuousLinearMap.fst ℝ U V
  change ‖iteratedFDeriv ℝ n (L ∘ u) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hu.contDiffAt hn]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))

#print axioms scaled_rate
#print axioms fst_bound
end EMKG.Full.Geometry.Charged.Jets

