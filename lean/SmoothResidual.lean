import SignedConsistency
import Transfer

/-!
# Uniform signed residuals from a single smooth profile

The second parameter derivative is continuously differentiable in the
joint variables. Compactness and convexity give a bound for it and a
Lipschitz estimate between two spatial samples. Applying the signed
average estimate to their difference retains the spatial increment,
which pays for the forward divided difference in the observation.
-/

noncomputable section
namespace EMKG.Full
open Set Filter Topology
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def timePartial (R : ℝ × E → CanonicalPoint) (z : ℝ × E) : CanonicalPoint :=
  fderiv ℝ R z (1,0)

private theorem partial_order {R : ℝ × E → CanonicalPoint} {z : ℝ × E}
    {n : WithTop ENat} (hr : ContDiffAt ℝ (n + 1) R z) :
    ContDiffAt ℝ n (timePartial R) z :=
  (hr.fderiv_right (m := n) le_rfl).clm_apply contDiffAt_const

private theorem curve_derivative {R : ℝ × E → CanonicalPoint} {x : E} {t : ℝ}
    (hr : DifferentiableAt ℝ R (t,x)) :
    HasDerivAt (fun s => R (s,x)) (timePartial R (t,x)) t :=
  hr.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)) rfl

private theorem curve_second {R : ℝ × E → CanonicalPoint} {x : E} {t : ℝ}
    (hr : ContDiffAt ℝ 3 R (t,x)) :
    ContDiffAt ℝ 2 (fun s => R (s,x)) t ∧
    HasDerivAt (deriv (fun s => R (s,x))) (timePartial (timePartial R) (t,x)) t := by
  have hline : ContDiffAt ℝ 2 (fun s : ℝ => (s,x)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨(hr.of_le (by norm_num : (2 : WithTop ENat) ≤ 3)).comp t hline, ?_⟩
  have hd : ContDiffAt ℝ 2 (timePartial R) (t,x) := partial_order (n := 2) hr
  apply (curve_derivative (hd.differentiableAt (by norm_num))).congr_of_eventuallyEq
  have he : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 3 R (s,x) :=
    hline.continuousAt.eventually (hr.eventually (by norm_num))
  filter_upwards [he] with s hs
  exact (curve_derivative (hs.differentiableAt (by norm_num))).deriv

private theorem curve_second_sub {R : ℝ × E → CanonicalPoint} {x y : E} {t : ℝ}
    (hx : ContDiffAt ℝ 3 R (t,x)) (hy : ContDiffAt ℝ 3 R (t,y)) :
    ContDiffAt ℝ 2 (fun s => R (s,x) - R (s,y)) t ∧
    deriv (deriv (fun s => R (s,x) - R (s,y))) t =
      timePartial (timePartial R) (t,x) - timePartial (timePartial R) (t,y) := by
  obtain ⟨hcx, hdx⟩ := curve_second hx
  obtain ⟨hcy, hdy⟩ := curve_second hy
  refine ⟨hcx.sub hcy, HasDerivAt.deriv ?_⟩
  apply (hdx.fun_sub hdy).congr_of_eventuallyEq
  filter_upwards [hcx.eventually (by norm_num), hcy.eventually (by norm_num)] with s h₁ h₂
  exact deriv_sub (h₁.differentiableAt (by norm_num)) (h₂.differentiableAt (by norm_num))

/-- The arithmetic signed error is of order two both in value and in its
spatial Lipschitz bound, uniformly on the fixed compact convex chart. -/
theorem signed_profile_control (S : Set E) (R : ℝ × E → CanonicalPoint)
    (hc : IsCompact S) (hv : Convex ℝ S)
    (hr : ∀ z ∈ (Icc (-1 : ℝ) 1) ×ˢ S, ContDiffAt ℝ 3 R z) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      (∀ x ∈ S, ‖signedError h (fun t => R (t,x))‖ ≤ P*h^2) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖signedError h (fun t => R (t,x)) - signedError h (fun t => R (t,y))‖ ≤
          (P*‖x-y‖)*h^2) := by
  let D := timePartial (timePartial R)
  have hd : ContDiffOn ℝ 1 D (Icc (-1 : ℝ) 1 ×ˢ S) := by
    intro z hz
    exact (partial_order (n := 1) (partial_order (n := 2) (hr z hz))).contDiffWithinAt
  have compact := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hc
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨L, hL⟩ := hd.exists_lipschitzOnWith one_ne_zero ((convex_Icc _ _).prod hv) compact
  let P := max M (L : ℝ)
  have hp : 0 ≤ P := L.coe_nonneg.trans (le_max_right _ _)
  refine ⟨P, hp, ?_⟩
  intro h hh hh1
  have incl : Icc (-h) h ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (neg_le_neg hh1) hh1
  constructor
  · intro x hx
    apply signed_average hh
    intro t ht
    have hz : (t,x) ∈ Icc (-1 : ℝ) 1 ×ˢ S := ⟨incl ht, hx⟩
    obtain ⟨hs, he⟩ := curve_second (hr (t,x) hz)
    refine ⟨hs, ?_⟩
    rw [he.deriv]
    exact (hM _ hz).trans (le_max_left _ _)
  · intro x hx y hy
    have eq : signedError h (fun t => R (t,x)) - signedError h (fun t => R (t,y)) =
        signedError h (fun t => R (t,x) - R (t,y)) := by
      unfold signedError
      module
    rw [eq]
    apply signed_average hh
    intro t ht
    have hz : (t,x) ∈ Icc (-1 : ℝ) 1 ×ˢ S := ⟨incl ht, hx⟩
    have hw : (t,y) ∈ Icc (-1 : ℝ) 1 ×ˢ S := ⟨incl ht, hy⟩
    obtain ⟨hs, he⟩ := curve_second_sub (hr (t,x) hz) (hr (t,y) hw)
    refine ⟨hs, ?_⟩
    rw [he]
    have hn : ‖(t,x) - (t,y)‖ ≤ ‖x-y‖ := by
      refine norm_prod_le_iff.mpr ⟨?_, le_rfl⟩
      simp only [Prod.fst_sub, sub_self, norm_zero, norm_nonneg]
    exact (hL.norm_sub_le hz hw).trans (mul_le_mul (le_max_right _ _) hn (norm_nonneg _) hp)

/-- Transfer to any grid admitting a nearby representative for each
forward shift. Equality of the profile at these representatives includes
periodic sampling across the boundary of a fundamental domain. -/
theorem smooth_signed_residual (S : Set E) (R : ℝ × E → CanonicalPoint)
    (hc : IsCompact S) (hv : Convex ℝ S)
    (hr : ∀ z ∈ (Icc (-1 : ℝ) 1) ×ˢ S, ContDiffAt ℝ 3 R z) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {G : Type} (T : Shifts G) (h : ℝ) (p : G → E),
      0 < h → h ≤ 1 → (∀ x, p x ∈ S) →
      (∀ i x, ∃ z ∈ S, ‖z - p x‖ ≤ h ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, R (s,z) = R (s,p (T i x))) →
      FirstBound T h (fromSites (fun x => signedError h (fun s => R (s,p x)))) P := by
  obtain ⟨P, hP, control⟩ := signed_profile_control S R hc hv hr
  refine ⟨P, hP, ?_⟩
  intro G T h p hh hh1 hp hs
  obtain ⟨size, diff⟩ := control h hh.le hh1
  let err (x : E) := signedError h (fun s => R (s,x))
  let r (x : G) := (h^2)⁻¹ • err (p x)
  have h2 := sq_pos_of_pos hh
  have scale (u : CanonicalPoint) (C : ℝ) (hu : ‖u‖ ≤ C*h^2) :
      ‖(h^2)⁻¹ • u‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_le_iff₀ h2, mul_comm]
    exact hu
  have value (x : G) : ‖r x‖ ≤ P := scale _ _ (size (p x) (hp x))
  have delta (i : Fin 3) (x : G) : ‖r (T i x) - r x‖ ≤ P * |h| := by
    obtain ⟨z, hz, hd, he⟩ := hs i x
    have eq : err z = err (p (T i x)) := by
      have hh' : h ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hh1⟩
      have hm : -h ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hh1, by linarith⟩
      simp only [err, signedError, he h hh', he (-h) hm, he 0 (by constructor <;> norm_num)]
    unfold r
    rw [← eq, ← smul_sub, abs_of_pos hh]
    exact (scale _ _ (diff z hz (p x) (hp x))).trans (mul_le_mul_of_nonneg_left hd hP)
  have hb := sample_first_bound T h P hP r value delta
  simpa only [r, smul_inv_smul₀ h2.ne', err] using hb

#print axioms signed_profile_control
#print axioms smooth_signed_residual
end EMKG.Full
