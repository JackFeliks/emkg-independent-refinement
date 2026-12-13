import Mathlib

/-! Compact control of a two-point functional whose first differential vanishes
on the diagonal locally about each comparison state. The neighbourhood hypothesis
allows differentiation in all diagonal directions even at the boundary of S. -/

namespace EMKG.Full.PositiveStep
open Set Filter
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiating the zero first differential along the diagonal kills one
Hessian slot. Symmetry gives the cancellation in the other slot as well. -/
theorem diagonal_hessian {g : V × V → ℝ} {y : V}
    (hg : ContDiffAt ℝ 3 g (y, y))
    (hz : ∀ᶠ u in 𝓝 y, fderiv ℝ g (u, u) = 0) (z : V × V) (w : V) :
    (fderiv ℝ (fderiv ℝ g) (y, y) z) (w, w) = 0 := by
  let D := (ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)
  have hg' : ContDiffAt ℝ 2 (fderiv ℝ g) (D y) := hg.fderiv_right (by norm_num)
  have hd := (hg'.differentiableAt (by norm_num)).hasFDerivAt.comp y D.hasFDerivAt
  have he : (fderiv ℝ g ∘ D) =ᶠ[𝓝 y] fun _ => 0 := hz
  have hzero := hd.unique ((hasFDerivAt_const (𝕜 := ℝ) 0 y).congr_of_eventuallyEq he)
  rw [(hg.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq z (w, w)]
  exact congrArg (fun A : V →L[ℝ] (V × V →L[ℝ] ℝ) => A w z) hzero

/-- A common Lipschitz bound for the Hessian and quadratic Taylor bound for
the first differential, together with exact cancellation on diagonal tangents. -/
theorem diagonal_control {g : V × V → ℝ} {S : Set V}
    (hc : IsCompact S) (hv : Convex ℝ S)
    (hg : ∀ p ∈ S ×ˢ S, ContDiffAt ℝ 3 g p)
    (hz : ∀ y ∈ S, ∀ᶠ z in 𝓝 y, fderiv ℝ g (z, z) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖fderiv ℝ g (x, y) - fderiv ℝ (fderiv ℝ g) (y, y) (x-y, 0)‖ ≤ C * ‖x-y‖ ^ 2) ∧
      (∀ p ∈ S ×ˢ S, ∀ q ∈ S ×ˢ S,
        ‖fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q‖ ≤ C * ‖p-q‖) ∧
      (∀ y ∈ S, ∀ z : V × V, ∀ w : V, (fderiv ℝ (fderiv ℝ g) (y, y) z) (w, w) = 0) := by
  have dg : ∀ p ∈ S ×ˢ S, ContDiffAt ℝ 2 (fderiv ℝ g) p := fun p hp =>
    (hg p hp).fderiv_right (by norm_num)
  have d2g : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ g)) (S ×ˢ S) := fun p hp =>
    ((dg p hp).fderiv_right (by norm_num)).contDiffWithinAt
  obtain ⟨K, hK⟩ := d2g.exists_lipschitzOnWith one_ne_zero (hv.prod hv) (hc.prod hc)
  refine ⟨K, K.coe_nonneg, ?_, fun _ hp _ hq => hK.norm_sub_le hp hq,
    fun y hy => diagonal_hessian (hg (y, y) ⟨hy, hy⟩) (hz y hy)⟩
  intro x hx y hy
  have sub := (hv.prod hv).segment_subset
    (show (y, y) ∈ S ×ˢ S from ⟨hy, hy⟩) (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)
  have hd (p : V × V) (hp : p ∈ segment ℝ (y, y) (x, y)) :
      ‖fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) (y, y)‖ ≤
        (K : ℝ) * ‖(x, y) - (y, y)‖ :=
    (hK.norm_sub_le (sub hp) ⟨hy, hy⟩).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hp) K.coe_nonneg)
  have ht := (convex_segment (y, y) (x, y)).norm_image_sub_le_of_norm_fderiv_le'
    (fun p hp => (dg p (sub hp)).differentiableAt (by norm_num)) hd
    (left_mem_segment ℝ (y, y) (x, y)) (right_mem_segment ℝ (y, y) (x, y))
  simpa only [(hz y hy).self_of_nhds, sub_zero, Prod.mk_sub_mk, sub_self, Prod.norm_mk,
    norm_zero, max_eq_left (norm_nonneg _), sq, mul_assoc] using ht

#print axioms diagonal_hessian
#print axioms diagonal_control

end EMKG.Full.PositiveStep
