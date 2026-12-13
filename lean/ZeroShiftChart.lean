import GeometricChart

/-! A single open convex admissible neighborhood of the image of a
zero-shift field on a compact spacetime slab. The compact closed convex
hull retains positivity in every spatial quadratic-form direction. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Metric Matrix Physical
open scoped Topology ContDiff
set_option maxHeartbeats 1300000

private def spatialFormLinear (v : Spatial) : V →L[ℝ] ℝ := bounded {
  toFun := fun X => v ⬝ᵥ (q X *ᵥ v)
  map_add' := by
    intro X Y
    have e : q (X+Y) = q X + q Y := by
      ext i j
      simp only [q,Matrix.of_apply,PiLp.add_apply,Matrix.add_apply,add_div]
    rw [e,Matrix.add_mulVec,dotProduct_add]
  map_smul' := by
    intro c X
    have e : q (c • X) = c • q X := by
      ext i j
      exact q_scale c X i j
    rw [e,Matrix.smul_mulVec,dotProduct_smul]
    rfl }

/-- A positive continuous linear observable on a compact image has a
positive minimum, which bounds it below on the entire closed convex hull. -/
private theorem positive_closedHull {K : Set V} (hk : IsCompact K) (hne : K.Nonempty)
    (L : V →L[ℝ] ℝ) (hp : ∀ X ∈ K, 0 < L X) {Y : V} (hY : Y ∈ closedConvexHull ℝ K) : 0 < L Y := by
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne L.continuous.continuousOn
  have H := closedConvexHull_min (t := L ⁻¹' Ici (L x)) (s := K)
    (fun z hz => hmin hz) ((convex_Ici (L x)).linear_preimage L.toLinearMap)
    (isClosed_Ici.preimage L.continuous)
  exact (hp x hx).trans_le (H hY)

/-- The compact closed convex hull of a zero-shift family lies strictly
inside the physical admissible set, including when metrics do not commute. -/
theorem compact_zeroShift_chart {K : Set V} (hk : IsCompact K)
    (pd : ∀ X ∈ K, (q X).PosDef) (pos : ∀ X ∈ K, 0 < N X) (zero : ∀ X ∈ K, shift X = 0) :
    ∃ S : Set V, IsOpen S ∧ Convex ℝ S ∧ S ⊆ admissibleConfigs ∧ K ⊆ S := by
  by_cases ne : K.Nonempty
  · let C := closedConvexHull ℝ K
    obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hk.isBounded
    have hC : IsCompact C := (isCompact_closedBall (0:V) R).of_isClosed_subset
      isClosed_closedConvexHull (closedConvexHull_min hR (convex_closedBall _ _) isClosed_closedBall)
    have inside : C ⊆ admissibleConfigs := by
      intro Y hY
      have lapse : 0 < N Y := positive_closedHull hk ne (EuclideanSpace.proj (𝕜 := ℝ) 6) pos hY
      have core (v : Spatial) (hv : v ≠ 0) : 0 < v ⬝ᵥ (q Y *ᵥ v) := by
        apply positive_closedHull hk ne (spatialFormLinear v) _ hY
        intro X hX
        change 0 < v ⬝ᵥ (q X *ᵥ v)
        simpa only [star_trivial] using (pd X hX).dotProduct_mulVec_pos hv
      have hz : shift Y = 0 := by
        funext i
        let L : V →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (⟨i.val + 7,by omega⟩ : Fin 10)
        have H := closedConvexHull_min (s := K) (t := L ⁻¹' {0})
          (fun X hX => show L X = 0 from congrFun (zero X hX) i)
          ((convex_singleton (𝕜 := ℝ) (0:ℝ)).linear_preimage L.toLinearMap)
          (isClosed_singleton.preimage L.continuous)
        exact H hY
      refine ⟨posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩,lapse,?_⟩
      · simpa only [IsHermitian,conjTranspose_eq_transpose_of_trivial] using q_symmetric Y
      · intro v hv; simpa only [star_trivial] using core v hv
      · simp [Timelike,hz,sq_pos_of_pos lapse]
    obtain ⟨δ,hδ,sub⟩ := hC.exists_cthickening_subset_open admissible_open inside
    exact ⟨thickening δ C,isOpen_thickening,convex_closedConvexHull.thickening δ,
      (thickening_subset_cthickening δ C).trans sub,subset_closedConvexHull.trans (self_subset_thickening hδ C)⟩
  · exact ⟨∅,isOpen_empty,convex_empty,empty_subset _,fun a ha => (ne ⟨a,ha⟩).elim⟩

theorem zeroShift_chart (X : SpaceTime → V) (hX : Continuous X)
    (pd : ∀ z, (q (X z)).PosDef) (pos : ∀ z, 0 < N (X z)) (zero : ∀ z, shift (X z) = 0) (τ : ℝ) :
    ∃ S : Set V, IsOpen S ∧ Convex ℝ S ∧ S ⊆ admissibleConfigs ∧
      ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, X (t,x) ∈ S := by
  let K := X '' ((Icc 0 τ) ×ˢ cube)
  have hc : IsCompact K := (isCompact_Icc.prod (isCompact_Icc : IsCompact cube)).image hX
  obtain ⟨S,ho,hv,had,hsub⟩ := compact_zeroShift_chart hc
    (by rintro _ ⟨z,_,rfl⟩; exact pd z) (by rintro _ ⟨z,_,rfl⟩; exact pos z)
    (by rintro _ ⟨z,_,rfl⟩; exact zero z)
  exact ⟨S,ho,hv,had,fun t ht x hx => hsub ⟨(t,x),⟨ht,hx⟩,rfl⟩⟩

#print axioms zeroShift_chart
end EMKG.Full.Geometry
