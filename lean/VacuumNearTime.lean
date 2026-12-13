import DirectLimit

/-! Spectral Lipschitz control in physical time. The coefficient derivative
is the Fourier coefficient of the field's time derivative. Three extra
powers of decay make the resulting square bound summable in dimension three. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open scoped ContDiff
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

private theorem cap_from_three {s : ℕ} {a : Freq → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ d : Freq, wt (s+3) d * ‖a d‖ ≤ B) :
    Cap s a (B * Real.sqrt (∑' d : Freq, ((1+‖d‖)⁻¹)^6)) := by
  have hr : 0 ≤ ∑' d : Freq, ((1+‖d‖)⁻¹)^6 := tsum_nonneg fun _ => by positivity
  refine ⟨by positivity,fun Ω => ?_⟩
  unfold Budget
  rw [mul_pow,Real.sq_sqrt hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (series3.sum_le_tsum Ω (fun d _ => by positivity)) (sq_nonneg B))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  have aux := bound d
  rw [show wt (s+3) d = wt s d * (1+‖d‖)^3 by simp [wt,pow_add],
    mul_right_comm] at aux
  have g := (le_div_iff₀ (by positivity : 0 < (1+‖d‖)^3)).mpr aux
  exact (pow_le_pow_left₀ (mul_nonneg (wt_pos s d).le (norm_nonneg _)) g 2).trans_eq
    (by rw [div_eq_mul_inv,mul_pow,← inv_pow,← pow_mul])

theorem scalar_cap_time (s : ℕ) (T : ℝ) (g : SpaceTime → ℝ)
    (hg : ContDiff ℝ ∞ g) (pg : FieldPeriodic g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      Cap s (sourceCoeff (fun x => g (t,x)) - sourceCoeff (fun x => g (u,x))) (B*|t-u|) := by
  obtain ⟨A,hA,h⟩ := Family.slab_fourier_point (s+3) T _
    (field_derivative_smooth hg timeAxis) (field_derivative_periodic hg pg timeAxis)
  refine ⟨A * Real.sqrt (∑' d : Freq, ((1+‖d‖)⁻¹)^6), by positivity, fun t ht u hu => ?_⟩
  rw [mul_right_comm]
  apply cap_from_three (by positivity)
  intro d
  let c := wt (s+3) d
  let F (r : ℝ) := c • sourceCoeff (fun x => g (r,x)) d
  let D (r : ℝ) := c • sourceCoeff (fun x => fderiv ℝ g (r,x) timeAxis) d
  have hc : 0 ≤ c := (wt_pos _ _).le
  have hd (r : ℝ) : HasDerivAt F (D r) r := (Family.sourceCoeff_time g hg d r).const_smul c
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) : ‖D r‖ ≤ A := by
    unfold D
    rw [norm_smul,Real.norm_of_nonneg hc]
    exact h r hr d
  have m := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd r).hasDerivWithinAt) hb hu ht
  unfold F at m
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hc,Real.norm_eq_abs] at m
  exact m

theorem config_cap_time (s : ℕ) (T : ℝ) (f : Fields) (hf : RegularFields f)
    (pf : PeriodicFields f) (center : Physical.V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
      Cap s (Family.gravitySpectrum center (fun x => GravityEquation.state f (t,x)) -
        Family.gravitySpectrum center (fun x => GravityEquation.state f (u,x))) (B*|t-u|) := by
  let g (i : Fin 10) (z : SpaceTime) := f.X z i - center i
  have hg (i : Fin 10) : ContDiff ℝ ∞ (g i) :=
    ((EuclideanSpace.proj i).contDiff.comp hf.X).sub contDiff_const
  have pg (i : Fin 10) : FieldPeriodic (g i) := by
    intro t x y h
    unfold g
    rw [pf.X t x y h]
  choose B pos bd using fun i => scalar_cap_time s T (g i) (hg i) (pg i)
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ => pos i,fun t ht u hu => ?_⟩
  rw [Finset.sum_mul]
  apply Family.raw_cap
  intro i
  simp only [Family.gravitySpectrum,GravityEquation.rebuild_state,fieldJet,Pi.sub_apply]
  exact bd i t ht u hu

#print axioms scalar_cap_time
#print axioms config_cap_time
end EMKG.Full.Length
