import GaussTime

/-!
# Second-order sampling of the Gauss density

The nodal charge agrees exactly. The backward divergence of the sampled
electric field is a centered secant between two physical edge midpoints.
Writing it as a symmetric average of half-step quotients gives a uniform
estimate, also across the seams of the period cube.
-/
noncomputable section
namespace EMKG.Full
open Set Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

private def electricProfile (f : Fields) (p : SignedPoint) : ℝ :=
  ∑ i, signedQuotient (f.E i) (direction i) (p.1/2,p.2)

private theorem electricProfile_smooth (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (electricProfile f) := by
  apply ContDiff.sum
  intro i _
  exact (signedQuotient_smooth (hf.E i) _).comp
    (by fun_prop : ContDiff ℝ ∞ (fun p : SignedPoint => (p.1/2,p.2)))

private theorem centered_electric {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g)
    (w z : SpaceTime) (h : ℝ) (hh : h ≠ 0) :
    (g (z + (h/2) • w) - g (z + (-h/2) • w)) / h =
      (2 : ℝ)⁻¹ • (signedQuotient g w (h/2,z) + signedQuotient g w (-h/2,z)) := by
  rw [signedQuotient_ne hg _ _ _ (div_ne_zero hh (by norm_num)),
    signedQuotient_ne hg _ _ _ (div_ne_zero (neg_ne_zero.mpr hh) (by norm_num))]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem gauss_error_eq (e : ℝ) (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (n : ℕ) (t : ℝ) (x : Grid n) :
    Repair.Midpoint.Gauge.density (moves n) (spacing n) e (samplePhase f n t).2 x -
        continuumGauss e f (t,location n x) =
      signedError (spacing n) (fun s => electricProfile f (s,t,location n x)) := by
  let z : SpaceTime := (t,location n x)
  let E := (samplePhase f n t).2.2.1
  let charge := e * Repair.Midpoint.charge (f.p z) (f.φ z)
  change ((∑ i, (E i x - E i ((moves n i).symm x)) / spacing n) + charge) -
    ((∑ i, spatialD (f.E i) z i) + charge) = _
  rw [add_sub_add_right_eq_sub]
  simp only [signedError, electricProfile, zero_div, signedQuotient_zero, spatialD,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  apply congrArg (fun r : ℝ => r - ∑ i, fderiv ℝ (f.E i) z (direction i))
  apply Finset.sum_congr rfl
  intro i _
  have minus : E i ((moves n i).symm x) =
      f.E i (z + (-spacing n/2) • direction i) :=
    congrArg (fun j : OJet => j.2.2.1.2 i) (oProfile_sample f hf hp n t false x)
  rw [minus]
  exact centered_electric (hf.E i) (direction i) z (spacing n)
    (Repair.ProductWords.step_pos _).ne'

private def stepRate (R : SignedPoint → ℝ) (p : SignedPoint) : ℝ :=
  fderiv ℝ R p (1,0)

private theorem stepRate_smooth {R : SignedPoint → ℝ} (hr : ContDiff ℝ ∞ R) :
    ContDiff ℝ ∞ (stepRate R) :=
  (contDiff_infty_iff_fderiv.mp hr).2.clm_apply contDiff_const

private theorem deriv_stepRate {R : SignedPoint → ℝ} (hr : ContDiff ℝ ∞ R) (z : SpaceTime) :
    deriv (fun s => R (s,z)) = fun s => stepRate R (s,z) := by
  funext s
  have H := ((hr.differentiable (by simp) (s,z)).hasFDerivAt).comp_hasDerivAt_of_eq s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z)) rfl
  exact H.deriv

private theorem signed_spatial_bound (R : SignedPoint → ℝ) (hr : ContDiff ℝ ∞ R) (τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ t ∈ Icc 0 τ, ∀ x ∈ cube,
      |signedError h (fun s => R (s,t,x))| ≤ C * h^2 := by
  have hc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) τ ×ˢ cube) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc (α := Spatial)))
  have hd := stepRate_smooth hr
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (stepRate_smooth hd).continuous.continuousOn
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro h hh hh1 t ht x hx
  rw [← Real.norm_eq_abs]
  apply signed_average hh
  intro s hs
  have hs' : s ∈ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hh1) hh1 hs
  have hline : ContDiff ℝ 2 (fun r : ℝ => R (r,t,x)) :=
    (contDiff_infty.mp hr 2).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hline.contDiffAt, ?_⟩
  rw [deriv_stepRate hr, deriv_stepRate hd]
  exact (hC (s,t,x) ⟨hs', ht, hx⟩).trans (le_abs_self _)

theorem gauss_sampling (e τ : ℝ) (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      |Repair.Midpoint.Gauge.density (moves n) (spacing n) e (samplePhase f n t).2 x -
        continuumGauss e f (t,location n x)| ≤ C * (spacing n)^2 := by
  obtain ⟨C, hC, bound⟩ := signed_spatial_bound _ (electricProfile_smooth f hf) τ
  refine ⟨C, hC, ?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro t ht x
  rw [gauss_error_eq e f hf hp]
  exact bound _ (Repair.ProductWords.step_pos _).le (le_of_lt hn) t ht _ (location_box n x)

#print axioms gauss_sampling
end EMKG.Full
