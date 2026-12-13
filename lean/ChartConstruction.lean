import SignedTransfer

/-!
# From a configuration chart to a compact region of full observations

The zero-width observations form a compact set. A finite cover by small
balls, followed by convexification of their centers and closed thickening,
gives an ambient compact convex region. Only the configuration projection
is constrained by the input chart.
-/
noncomputable section
namespace EMKG.Full
open Set Metric
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

private theorem compact_convex_enclosure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K W : Set E} (hk : IsCompact K) (ho : IsOpen W)
    (hv : Convex ℝ W) (hin : K ⊆ W) :
    ∃ B : Set E, IsCompact B ∧ Convex ℝ B ∧ K ⊆ interior B ∧ B ⊆ W := by
  obtain ⟨δ, hδ, ht⟩ := hk.exists_cthickening_subset_open ho hin
  obtain ⟨C, hC, hfin, hcover⟩ := hk.finite_cover_balls hδ
  have hc := hfin.isCompact_convexHull ℝ
  refine ⟨cthickening δ (convexHull ℝ C), hc.cthickening,
    (convex_convexHull ℝ C).cthickening δ, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hcen, hball⟩ := mem_iUnion₂.mp (hcover hx)
    exact thickening_subset_interior_cthickening _ _
      (ball_subset_thickening (subset_convexHull ℝ C hcen) δ hball)
  · intro x hx
    rw [hc.cthickening_eq_biUnion_closedBall hδ.le] at hx
    obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp hx
    have hshift : C ⊆ (fun u => x-y+u) ⁻¹' W := by
      intro c hc'
      apply ht
      apply mem_cthickening_of_dist_le _ c _ _ (hC hc')
      rw [dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]
      exact mem_closedBall.mp hdist
    have he : x-y+y ∈ W := convexHull_min hshift (hv.translate_preimage_right (x-y)) hy
    rwa [sub_add_cancel] at he

theorem continuumObservation_continuous (f : Fields) (hf : RegularFields f) :
    Continuous (continuumObservation f) := by
  have he : continuumObservation f =
      fullProfile f ∘ (fun z : SpaceTime => (z.1,(0 : ℝ),z.2)) :=
    funext fun z => (fullProfile_zero f hf z.1 z.2).symm
  rw [he]
  exact (fullProfile_smooth f hf).continuous.comp (by fun_prop)

/-- A single open convex configuration chart on the continuum slab suffices.
No separate bounds on the observed derivatives or momenta are required. -/
theorem construct_chart (S : Set Physical.V) (f : Fields) (hf : RegularFields f) (τ : ℝ)
    (ho : IsOpen S) (hv : Convex ℝ S)
    (hs : ∀ X ∈ S, (Physical.q X).PosDef ∧ 0 < Physical.N X ∧ Timelike X)
    (hx : ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, f.X (t,x) ∈ S) :
    ∃ U : Region, (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧
      (∀ X ∈ U.chart, Timelike X) ∧ InChart U f τ := by
  let W := (fun j : Jet => j.2.1.1) ⁻¹' S
  let K := continuumObservation f '' (Icc 0 τ ×ˢ cube)
  have hopen : IsOpen W := ho.preimage (by fun_prop : Continuous (fun j : Jet => j.2.1.1))
  have hconv : Convex ℝ W := by
    intro x h₁ y h₂ a b ha hb hab
    exact hv h₁ h₂ ha hb hab
  have hk : IsCompact K :=
    ((isCompact_Icc (a := 0) (b := τ)).prod (isCompact_Icc (α := Spatial))).image
      (continuumObservation_continuous f hf)
  have hin : K ⊆ W := by
    rintro _ ⟨⟨t,x⟩, ⟨ht,hx'⟩, rfl⟩
    exact hx t ht x hx'
  obtain ⟨B, hc, hB, hobs, hsub⟩ := compact_convex_enclosure hk hopen hconv hin
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (f := fun z : Jet => z) continuousOn_id
  have good (j : Jet) (hj : j ∈ B) :
      (Physical.q j.2.1.1).PosDef ∧ 0 < Physical.N j.2.1.1 ∧ Timelike j.2.1.1 :=
    hs _ (hsub hj)
  have dom (j : Jet) (hj : j ∈ B) : Domain j :=
    ⟨(good j hj).1.det_pos, (good j hj).2.1⟩
  let U : Region := ⟨B, hc, hB, dom, |M|, abs_nonneg _, fun j hj => (hM j hj).trans (le_abs_self M)⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact (good j hj).1
  · rintro _ ⟨j, hj, rfl⟩
    exact (good j hj).2.2
  · intro t ht x hx'
    exact hobs (mem_image_of_mem _ (show (t,x) ∈ Icc 0 τ ×ˢ cube from ⟨ht, hx'⟩))

#print axioms continuumObservation_continuous
#print axioms construct_chart
end EMKG.Full
