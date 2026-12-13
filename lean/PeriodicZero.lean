import TorusDivergence

/-! A nonnegative continuous field with zero spatial integral vanishes
on the entire time slice. Density of the open cube handles the faces,
and periodicity extends the conclusion to all spatial representatives. -/
noncomputable section
namespace EMKG.Full
open Set MeasureTheory
open scoped Real

private theorem cube_dense_interior : cube ⊆ closure (interior cube) := by
  have hc : Convex ℝ cube := convex_Icc _ _
  have hn : (interior cube).Nonempty := by
    refine ⟨fun _ => π, mem_interior_iff_mem_nhds.mpr ?_⟩
    unfold cube
    apply pi_Icc_mem_nhds
    · exact fun _ => Real.pi_pos
    · exact fun _ => by linarith [Real.pi_pos]
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure

private theorem representative_in_cube (x : Spatial) :
    ∃ y ∈ cube, ∀ j, ∃ k : ℤ, x j = y j + (k : ℝ) * (2 * π) := by
  have hper : 0 < 2 * π := by positivity
  let y (j : Axis) := Int.fract (x j / (2 * π)) * (2 * π)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact mul_nonneg (Int.fract_nonneg _) hper.le
  · intro j
    exact mul_le_of_le_one_left hper.le (Int.fract_lt_one _).le
  · intro j
    refine ⟨⌊x j / (2 * π)⌋, ?_⟩
    unfold y Int.fract
    rw [sub_mul, div_mul_cancel₀ _ hper.ne', sub_add_cancel]

theorem periodic_integral_zero {F : SpaceTime → ℝ} (hc : Continuous F)
    (hp : FieldPeriodic F) (hn : ∀ z, 0 ≤ F z) (t : ℝ)
    (hz : spatialIntegral F t = 0) (x : Spatial) : F (t,x) = 0 := by
  have hslice : Continuous (fun y : Spatial => F (t,y)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have he : (fun y : Spatial => F (t,y)) =ᵐ[volume.restrict cube] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => hn (t,y)) (spatialIntegrable hc t)).mp hz
  have eq := Measure.eqOn_of_ae_eq he hslice.continuousOn continuousOn_const cube_dense_interior
  obtain ⟨y, hy, hxy⟩ := representative_in_cube x
  rw [hp t x y hxy]
  exact eq hy

#print axioms periodic_integral_zero
end EMKG.Full
