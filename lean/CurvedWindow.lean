import TorusElectric
import RicciPeriodicFields

/-!
Strict simultaneous matter and curvature bounds persist on a positive
closed time interval. The compactness argument uses a single spatial cell.
Periodicity extends its conclusion to every spatial point, including for
the Einstein tensor computed from the evolving metric and its inverse.
-/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter ADM ADM.Bridge Subsidiary ConstraintContact
open scoped Topology ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

/-- A common closed time interval for two strict, periodic scalar tests. -/
theorem periodic_window {T a c : ℝ} {M G : SpaceTime → ℝ} (hT : 0 < T)
    (hM : Continuous M) (hG : Continuous G) (pM : FieldPeriodic M) (pG : FieldPeriodic G)
    (initial : ∀ x : Spatial, a < M (0,x) ∧ G (0,x) < c) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Icc 0 t, ∀ x : Spatial, a < M (u,x) ∧ G (u,x) < c := by
  let V := {z : SpaceTime | a < M z ∧ G z < c}
  have O : IsOpen V :=
    (isOpen_lt continuous_const hM).inter (isOpen_lt hG continuous_const)
  have K : ({0} : Set ℝ) ×ˢ cube ⊆ V := by
    rintro ⟨s,x⟩ ⟨(rfl : s = 0),_⟩
    exact initial x
  obtain ⟨A,B,hA,_,ha,hb,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc O K
  obtain ⟨r,hr,sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds (singleton_subset_iff.mp ha)))
  refine ⟨min T r,lt_min hT hr,min_le_left _ _,fun u hu x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [pM _ _ _ hxy,pG _ _ _ hxy]
  exact h (show (u,y) ∈ A ×ˢ B from ⟨sub ⟨hu.1,hu.2.trans (min_le_right _ _)⟩,hb hy⟩)

/-- The bounds may be prescribed for any regular periodic fields. No
vanishing-shift assumption is needed at later times. -/
theorem curved_window_of {T e μ a c : ℝ} {f : Fields} (hT : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f)
    (initial : ∀ x : Spatial, a < normalMatterEnergy e μ f (0,x) ∧
      einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (0,x) < c) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Icc 0 t, ∀ x : Spatial,
      a < normalMatterEnergy e μ f (u,x) ∧
      einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (u,x) < c := by
  have D : ConstraintContact.Data 0 f f := ⟨hf,hf,fun _ _ _ => rfl⟩
  have M := D.normalEnergy e μ
  have hg := Bridge.metric_smooth hf
  have hi := smooth_inverseMetric hg (fun z => (Bridge.metric_det_neg hf z).ne)
  have pg := Bridge.metric_periodic pf
  exact periodic_window hT M.left.continuous (einsteinOf_smooth hg hi none none).continuous
    (M.periodic pf) (einsteinOf_periodic hg hi pg (inverseMetric_periodic pg) none none) initial

theorem curved_window_all {T : ℝ} {b f : Fields} (S : SmoothLimit.Spacetime 1 2 1 T b f)
    (energy : ∀ x : Spatial, 1 ≤ normalMatterEnergy 2 1 f (0,x))
    (curve : ∀ x : Spatial,
      einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (0,x) ≤ -1/2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Icc 0 t, ∀ x : Spatial,
      1/2 < normalMatterEnergy 2 1 f (u,x) ∧
      einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (u,x) < -1/4 :=
  curved_window_of S.pos S.regular S.periodic fun x =>
    ⟨lt_of_lt_of_le (by norm_num) (energy x),lt_of_le_of_lt (curve x) (by norm_num)⟩

theorem curved_window {T : ℝ} {b f : Fields} (S : SmoothLimit.Spacetime 1 2 1 T b f)
    (energy : ∀ x : Spatial, 1 ≤ normalMatterEnergy 2 1 f (0,x))
    (curve : ∀ x : Spatial,
      einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (0,x) ≤ -1/2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧ ∀ u ∈ Icc 0 t, ∀ x ∈ cube,
      1/2 < normalMatterEnergy 2 1 f (u,x) ∧
      einsteinOf (Bridge.metric f) (inverseMetric (Bridge.metric f)) none none (u,x) < -1/4 := by
  obtain ⟨t,ht,htT,h⟩ := curved_window_all S energy curve
  exact ⟨t,ht,htT,fun u hu x _ => h u hu x⟩

#print axioms periodic_window
#print axioms curved_window_of
#print axioms curved_window_all
#print axioms curved_window
end EMKG.Full.Geometry.Charged.Jets.Cauchy
