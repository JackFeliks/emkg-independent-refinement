import ZeroShiftChart
import ConstrainedLimit

/-! Compactness gives a single comparison region on a positive time
interval even when the shift begins to evolve immediately. -/
noncomputable section
namespace EMKG.Full.Geometry
open Set Physical Filter Metric
open scoped Topology ContDiff

theorem initial_slab_chart (X : SpaceTime → V) (hx : Continuous X)
    (pd : ∀ x ∈ cube, (q (X (0,x))).PosDef) (pos : ∀ x ∈ cube, 0 < N (X (0,x)))
    (zero : ∀ x ∈ cube, shift (X (0,x)) = 0) :
    ∃ τ > 0, ∃ S : Set V, IsOpen S ∧ Convex ℝ S ∧ S ⊆ admissibleConfigs ∧
      ∀ t ∈ Icc 0 τ, ∀ x ∈ cube, X (t,x) ∈ S := by
  let K := (fun x : Spatial => X (0,x)) '' cube
  have hc : IsCompact K := isCompact_Icc.image (hx.comp (continuous_const.prodMk continuous_id))
  obtain ⟨S,ho,hv,had,cover⟩ := compact_zeroShift_chart hc
    (by rintro _ ⟨x,hx,rfl⟩; exact pd x hx) (by rintro _ ⟨x,hx,rfl⟩; exact pos x hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact zero x hx)
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ X ⁻¹' S := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),hm⟩
    exact cover ⟨x,hm,rfl⟩
  obtain ⟨A,B,hA,_,ha,hb,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage hx) incl
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp
    (hA.mem_nhds (singleton_subset_iff.mp ha))
  refine ⟨r/2,by positivity,S,ho,hv,had,?_⟩
  intro t ht x hm
  refine hsub ⟨ball ?_,hb hm⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  linarith [ht.2]

theorem evolving_constrained_limit {κ e μ : ℝ} (f : Fields) (hf : RegularFields f)
    (hp : PeriodicFields f) (hκ : κ ≠ 0) (he : e ≠ 0)
    (pd : ∀ x ∈ cube, (q (f.X (0,x))).PosDef) (zero : ∀ x ∈ cube, shift (f.X (0,x)) = 0)
    (gauss0 : ∀ x ∈ cube, continuumGauss e f (0,x) = 0)
    (law : ∀ T ≥ 0, VariationalLaw κ e μ T f) :
    ∃ τ > 0, ∃ U : Region, ConstrainedConclusion U κ e μ τ f := by
  obtain ⟨τ,hτ,S,ho,hv,had,cover⟩ := initial_slab_chart f.X hf.X.continuous pd
    (fun x _ => hf.lapse (0,x)) zero
  refine ⟨τ,hτ,?_⟩
  apply emkg_constrained_limit κ e μ τ hκ he hτ.le _ isOpen_univ convex_univ (subset_univ _)
    f _ _ (law τ hτ.le) S ho hv (fun _ hm => had hm) cover gauss0
  · exact ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
      fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
      fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  · exact ⟨fun t _ => hp.X t,fun t _ => hp.P t,fun i t _ => hp.A i t,fun t _ => hp.φ t,
      fun i t _ => hp.E i t,fun t _ => hp.p t⟩

end EMKG.Full.Geometry
