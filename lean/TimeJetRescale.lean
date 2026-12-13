import TimeJetBase

/-! A diagonal bound for a Borel series. Compress only the time coordinate.
The coefficient rⁿ offsets every derivative of order strictly below n. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1300000

private def timeScale (r : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
  (r⁻¹ • ContinuousLinearMap.fst ℝ ℝ Spatial).prod (ContinuousLinearMap.snd ℝ ℝ Spatial)

private theorem timeScale_apply (r : ℝ) (z : SpaceTime) :
    timeScale r z = (z.1/r,z.2) := by
  simp [timeScale,div_eq_mul_inv,mul_comm]

private theorem timeScale_norm {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ‖timeScale r‖ ≤ r⁻¹ := by
  rw [timeScale,ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  refine max_le ?_ ((ContinuousLinearMap.norm_snd_le _ _ _).trans ((one_le_inv₀ hr).mpr hr'))
  exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) (ContinuousLinearMap.norm_fst_le _ _ _)

private theorem scale_derivative_bound {H : SpaceTime → CanonicalPoint} (hs : ContDiff ℝ ∞ H)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (n k : ℕ) {M : ℝ}
    (hb : ∀ z, ‖iteratedFDeriv ℝ k H z‖ ≤ M) (z : SpaceTime) :
    ‖iteratedFDeriv ℝ k (fun y : SpaceTime => (r^n) • H (y.1/r,y.2)) z‖ ≤
      r^n * (|M| * (r⁻¹)^k) := by
  let L := timeScale r
  have E : (fun y : SpaceTime => (r^n) • H (y.1/r,y.2)) = (r^n) • (H ∘ L) := by
    funext y
    simp only [Pi.smul_apply,Function.comp_apply,L,timeScale_apply]
  have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top)
  have S : ContDiffAt ℝ k (H ∘ L) z := ((hs.comp L.contDiff).of_le hk).contDiffAt
  rw [E,iteratedFDeriv_const_smul_apply S,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr n),
    L.iteratedFDeriv_comp_right hs z hk]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le n)
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul ((hb _).trans (le_abs_self M))
    (pow_le_pow_left₀ (norm_nonneg L) (timeScale_norm hr hr') k) (by positivity) (abs_nonneg M)

theorem rescale (n : ℕ) {H : SpaceTime → CanonicalPoint} (hs : ContDiff ℝ ∞ H)
    (hb : ∀ k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k H z‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧
      let F := fun z : SpaceTime => (r^n) • H (z.1/r,z.2)
      (∀ k < n, ∀ z, ‖iteratedFDeriv ℝ k F z‖ ≤ (1/2:ℝ)^n) ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ z, ‖iteratedFDeriv ℝ k F z‖ ≤ M) := by
  choose M hM using hb
  let A := 1 + ∑ i ∈ Finset.range n, |M i|
  have hA : 0 < A := by unfold A; positivity
  let r := min 1 ((1/2:ℝ)^n / A)
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hr' : r ≤ 1 := min_le_left _ _
  have small : r * A ≤ (1/2:ℝ)^n := (le_div_iff₀ hA).mp (min_le_right _ _)
  refine ⟨r,hr,?_,fun k => ⟨_,scale_derivative_bound hs hr hr' n k (hM k)⟩⟩
  intro k hk z
  have m : |M k| ≤ A := by
    have B := Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hk)
    exact B.trans (le_add_of_nonneg_left zero_le_one)
  have p : r^(n-k) ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr' (show 1 ≤ n-k by omega)
  calc
    _ ≤ r^n * (|M k| * (r⁻¹)^k) := scale_derivative_bound hs hr hr' n k (hM k) z
    _ = r^(n-k) * |M k| := by rw [pow_sub₀ r hr.ne' hk.le,inv_pow]; ring
    _ ≤ r * A := mul_le_mul p m (abs_nonneg _) hr.le
    _ ≤ _ := small

#print axioms rescale
end EMKG.Full.Geometry.Charged.Jets
