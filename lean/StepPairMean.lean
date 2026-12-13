import StepPairStagger
import StepPairSample

/-! The projected pairing is an even scalar function of the signed length.
Its symmetric remainder is bounded on one compact set including the zero mesh. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Geometry.Charged.Jets
open MeasureTheory
namespace PairRule
variable {F : SpaceTime → ℝ} {τ : ℝ}

variable {R : ℝ × ProfilePoint → ℝ} {U : ℝ × ProfilePoint → CanonicalPoint}

def rate (R : ℝ × ProfilePoint → ℝ) (p : ℝ × ProfilePoint) :=
  fderiv ℝ R p (1,0)

theorem rate_smooth (hr : ContDiff ℝ ∞ R) : ContDiff ℝ ∞ (rate R) :=
  (contDiff_infty_iff_fderiv.mp hr).2.clm_apply contDiff_const

theorem rate_deriv (hr : ContDiff ℝ ∞ R) (z : ProfilePoint) :
    deriv (fun s => R (s,z)) = fun s => rate R (s,z) := by
  funext s
  exact (((hr.differentiable (by simp) (s,z)).hasFDerivAt).comp_hasDerivAt_of_eq s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z)) rfl).deriv

theorem even_estimate (hr : ContDiff ℝ ∞ R)
    (er : ∀ s p, R (-s,p) = R (s,p)) (τ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ p ∈ slabBox τ 1,
      |R (h,p) - R (0,p)| ≤ C * h^2 := by
  have hc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ slabBox τ 1) :=
    isCompact_Icc.prod (box_compact τ 1)
  have hd := rate_smooth hr
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (rate_smooth hd).continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro h hh hh1 p hp
  have E : signedError h (fun s => R (s,p)) = R (h,p) - R (0,p) := by
    simp only [signedError,er h p,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← E,← Real.norm_eq_abs]
  apply signed_average hh
  intro s hs
  have hs' : s ∈ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hh1) hh1 hs
  have hline : ContDiff ℝ 2 (fun r : ℝ => R (r,p)) :=
    (contDiff_infty.mp hr 2).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨hline.contDiffAt, ?_⟩
  rw [rate_deriv hr,rate_deriv hd]
  exact (hC (s,p) ⟨hs',hp⟩).trans (le_abs_self _)

theorem mean_smooth (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun w : ℝ × ProfilePoint => signedMean w.1 U w.2) :=
  (contDiff_const (c := (2:ℝ)⁻¹)).smul (h.add (h.comp ((contDiff_fst.neg).prodMk contDiff_snd)))

theorem mean_even (s : ℝ) (p : ProfilePoint) :
    signedMean (-s) U p = signedMean s U p := by simp [signedMean,add_comm]

theorem mean_zero (p : ProfilePoint) : signedMean 0 U p = U (0,p) := by
  rw [signedMean,neg_zero,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem point_error (κ e μ τ : ℝ) {f g : Fields} (hf : RegularFields f) (hg : RegularFields g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ x : Grid n,
      |pair (signedMean (spacing n) (hamiltonianVelocity κ e μ f) (sampleAt n t x))
          (signedMean (spacing n) (hamiltonianVelocity κ e μ g) (sampleAt n t x)) -
        pair (stagger (flow κ e μ f) (spacing n) (t,location n x))
          (stagger (flow κ e μ g) (spacing n) (t,location n x))| ≤ C * spacing n ^ 2 := by
  have H := pair_smooth (mean_smooth (hamiltonianVelocity_smooth κ e μ f hf))
    (mean_smooth (hamiltonianVelocity_smooth κ e μ g hg))
  obtain ⟨C,c,P⟩ := even_estimate H (by intro s p; simp only [mean_even s p]) τ
  refine ⟨C,c,?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro t ht x
  have hh : 0 ≤ spacing n := (Repair.ProductWords.step_pos _).le
  have V := P _ hh (le_of_lt hn) (sampleAt n t x)
    ⟨ht,⟨hh,le_of_lt hn⟩,location_box n x⟩
  simp only [sampleAt,mean_zero,hamiltonianVelocity_zero κ e μ f hf,
    hamiltonianVelocity_zero κ e μ g hg] at V
  exact V

#print axioms point_error
end PairRule
end EMKG.Full.Algebra
