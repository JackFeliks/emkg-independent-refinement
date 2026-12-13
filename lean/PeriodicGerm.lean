import TimeJetCutoff

/-! A smooth periodic solution on an open strip has a globally smooth
representative taking values in any open set containing the initial trace.
The original germ is retained at every point of a smaller closed slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Metric
open scoped ContDiff Topology
set_option maxHeartbeats 1500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {u : SpaceTime → E} {r : ℝ}

theorem periodic_germ (hr : 0 < r) (ho : IsOpen Ω)
    (hu : ∀ z : SpaceTime, z.1 ∈ Ioo (-r) r → ContDiffAt ℝ ∞ u z)
    (hp : FieldPeriodic u) (ha : ∀ x : Spatial, u (0,x) ∈ Ω) :
    ∃ (v : SpaceTime → E) (T : ℝ), 0 < T ∧ T < r ∧ ContDiff ℝ ∞ v ∧
      FieldPeriodic v ∧ (∀ z, v z ∈ Ω) ∧
      ∀ t ∈ Icc 0 T, ∀ x : Spatial, v =ᶠ[𝓝 (t,x)] u := by
  have H : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ interior (u ⁻¹' Ω) := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),_⟩
    exact mem_interior_iff_mem_nhds.mpr
      ((hu (0,x) H).continuousAt.preimage_mem_nhds (ho.mem_nhds (ha x)))
  obtain ⟨A,B,hA,_,ha',hb,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    isOpen_interior incl
  obtain ⟨δ,hδ,ballA⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hA.mem_nhds (singleton_subset_iff.mp ha')) (isOpen_Ioo.mem_nhds H))
  have sub : Icc (0:ℝ) (δ/2) ⊆ ball (0:ℝ) δ := by
    intro t ht
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (half_lt_self hδ)
  obtain ⟨s,hs,st,heq⟩ := time_cutoff (ball (0:ℝ) δ) (δ/2) (half_pos hδ).le
    isOpen_ball (convex_ball _ _) sub
  let S : SpaceTime → SpaceTime := fun z => (s z.1,z.2)
  have smooth : ContDiff ℝ ∞ S := (hs.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨u ∘ S,δ/2,half_pos hδ,(ballA (sub ⟨(half_pos hδ).le,le_rfl⟩)).2.2,
    contDiff_iff_contDiffAt.mpr (fun z =>
      (hu (S z) (ballA (st z.1)).2).comp z smooth.contDiffAt),
    fun t x y h => hp (s t) x y h,?_,?_⟩
  · rintro ⟨t,x⟩
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    change u (s t,x) ∈ Ω
    rw [hp (s t) x y hxy]
    have U : (s t,y) ∈ A ×ˢ B := ⟨(ballA (st t)).1,hb hy⟩
    change (s t,y) ∈ u ⁻¹' Ω
    exact interior_subset (hsub U)
  · intro t ht x
    have D : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) :=
      continuous_fst.continuousAt
    filter_upwards [D.eventually (heq t ht)] with z hz
    change u (s z.1,z.2) = u z
    rw [hz]

#print axioms periodic_germ
end EMKG.Full.Geometry.Charged.Jets
