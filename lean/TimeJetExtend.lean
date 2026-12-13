import TimeJetPatch

/-! Extend one analytic germ by smoothly mapping spacetime into its
analytic ball. One product neighbourhood preserves all time derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Metric
open scoped ContDiff Manifold Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 180000

theorem extend_germ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {v : SpaceTime → V} {z : SpaceTime} (h : AnalyticAt ℝ v z) :
    ∃ g : SpaceTime → V, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z] v := by
  obtain ⟨r,hr,hv⟩ := h.exists_ball_analyticOnNhd
  have H : ({z} : Set SpaceTime) ⊆ interior (ball z r) := by
    rw [isOpen_ball.interior_eq,singleton_subset_iff]
    exact mem_ball_self hr
  obtain ⟨χ,hχ,out,bounds⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,SpaceTime) (n:=⊤) isClosed_singleton H
  let L : SpaceTime → SpaceTime := fun y => χ y • y + (1 - χ y) • z
  have hs : ContDiff ℝ ∞ (fun y => χ y) := χ.contMDiff.contDiff
  have hl : ContDiff ℝ ∞ L :=
    (hs.smul contDiff_id).add ((contDiff_const.sub hs).smul contDiff_const)
  have inside (y : SpaceTime) : L y ∈ ball z r := by
    by_cases hy : y ∈ ball z r
    · exact (convex_ball z r) hy (mem_ball_self hr) (bounds y).1
        (sub_nonneg.mpr (bounds y).2) (by ring)
    · simpa only [L,out y hy,sub_zero,zero_smul,one_smul,zero_add] using
        (mem_ball_self hr : z ∈ ball z r)
  refine ⟨v ∘ L,contDiff_iff_contDiffAt.mpr (fun y =>
    (hv _ (inside y)).contDiffAt.comp y hl.contDiffAt),?_⟩
  have hz : z ∈ ({z} : Set SpaceTime) := rfl
  filter_upwards [hχ.filter_mono (nhds_le_nhdsSet hz)] with y hy
  simp only [Function.comp_apply,L,hy,sub_self,one_smul,zero_smul,add_zero]

theorem germ_slice {v g : SpaceTime → CanonicalPoint} {x : Spatial}
    (hg : ContDiff ℝ ∞ g) (eq : g =ᶠ[𝓝 (0,x)] v) :
    ∀ᶠ y in 𝓝 x, ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => v (t,y)) 0 = D n g (0,y) := by
  obtain ⟨I,hI,U,hU,inc⟩ := mem_nhds_prod_iff.mp
    (show {z | g z = v z} ∈ 𝓝 (0,x) from eq)
  filter_upwards [hU] with y hy
  have H : (fun t : ℝ => v (t,y)) =ᶠ[𝓝 (0:ℝ)] fun t => g (t,y) := by
    filter_upwards [hI] with t ht
    exact (show g (t,y) = v (t,y) from inc ⟨ht,hy⟩).symm
  intro n
  exact (H.iteratedDeriv n).self_of_nhds.trans (congrFun (Patch.slice_D hg y n) 0)

#print axioms extend_germ
#print axioms germ_slice
end EMKG.Full.Geometry.Charged.Jets
