import TorusLimit

/-! Compactness gives a single margin inside the admissible region and
a uniform velocity bound along all local lifts of speed at most one. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative
open Repair.Midpoint.Gauge (Shifts)
open scoped Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

/-- A compact profile in the interior admits a common closed-ball margin. -/
theorem profile_buffer (U : Region) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (Z : E → Jet) (hc : IsCompact S) (hz : ∀ p ∈ S, ContDiffAt ℝ 1 Z p)
    (hi : ∀ p ∈ S, Z p ∈ interior U.S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ S, ∀ z : Jet, ‖z - Z p‖ ≤ δ → z ∈ U.S := by
  have hc' : IsCompact (Z '' S) :=
    hc.image_of_continuousOn (fun p hp => (hz p hp).continuousAt.continuousWithinAt)
  have hi' : Z '' S ⊆ interior U.S := image_subset_iff.mpr hi
  obtain ⟨δ, hδ, hδ'⟩ := hc'.exists_cthickening_subset_open isOpen_interior hi'
  refine ⟨δ, hδ, ?_⟩
  intro p hp z hdist
  exact interior_subset (hδ' (Metric.mem_cthickening_of_dist_le z (Z p) δ (Z '' S)
    (mem_image_of_mem Z hp) (by rwa [dist_eq_norm])))

private theorem profile_jet_deriv {E P Y : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (o : Y) (A : P →L[ℝ] Y) (Z : E → Y)
    (v : ℝ → P) (p : ℝ → E) (t : ℝ) (hz : DifferentiableAt ℝ Z (p t))
    (dp : DifferentiableAt ℝ p t) (dv : DifferentiableAt ℝ v t)
    (he : ∀ᶠ s in 𝓝 t, o + A (v s) = Z (p s)) :
    A (deriv v t) = fderiv ℝ Z (p t) (deriv p t) := by
  have a : HasDerivAt (fun s => o + A (v s)) (A (deriv v t)) t :=
    (A.hasFDerivAt.comp_hasDerivAt t dv.hasDerivAt).const_add o
  have b : HasDerivAt (fun s => o + A (v s)) (fderiv ℝ Z (p t) (deriv p t)) t :=
    (hz.hasFDerivAt.comp_hasDerivAt t dp.hasDerivAt).congr_of_eventuallyEq he
  exact a.unique b

/-- The path and its lift need agree only near the time at which the
velocity is measured. The bound is chosen independently of the grid. -/
theorem profile_velocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (Z : E → Jet) (hc : IsCompact S) (hz : ∀ p ∈ S, ContDiffAt ℝ 1 Z p) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (v : ℝ → Phase G) (t : ℝ) (p : ℝ → E) (x : G), p t ∈ S →
      DifferentiableAt ℝ p t → ‖deriv p t‖ ≤ 1 → DifferentiableAt ℝ v t →
      (∀ᶠ s in 𝓝 t, slots (base h) (J T h) (v s) x = Z (p s)) →
      ‖J T h x (deriv v t)‖ ≤ L := by
  have hc' : ContinuousOn (fderiv ℝ Z) S :=
    fun p hp => ((hz p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn hc'
  refine ⟨|L|, abs_nonneg _, ?_⟩
  intro G _ T h v t p x hp dp hs dv he
  rw [profile_jet_deriv (base h) (J T h x) Z v p t
    ((hz _ hp).differentiableAt one_ne_zero) dp dv he]
  exact ((fderiv ℝ Z (p t)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hs).trans ((hL _ hp).trans (le_abs_self L)))

#print axioms profile_buffer
#print axioms profile_velocity
end EMKG.Full
