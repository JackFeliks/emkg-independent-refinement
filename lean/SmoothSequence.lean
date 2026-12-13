import SmoothPass
/-! An exact smooth-existence criterion with no analytic growth condition.
Only trace convergence and a vanishing pointwise equation residual enter
along with uniform bounds at each fixed order. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.SmoothLimit
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ T : ℝ} {f b : Fields} {a : ℕ → Fields}

structure Approximation (κ e μ T : ℝ) (b : Fields) (a : ℕ → Fields) : Prop where
  regular : ∀ n, RegularFields (a n)
  periodic : ∀ n, PeriodicFields (a n)
  bounds : Bounds (seqJet a)
  trace : ∀ x, Tendsto (fun n => fieldValue (a n) (0,x)) atTop (𝓝 (fieldValue b (0,x)))
  error : ∀ t ∈ Icc 0 T, ∀ x : Spatial,
    Tendsto (fun n => timeField (a n) (t,x) - flow κ e μ (a n) (t,x)) atTop (𝓝 0)

structure Development (κ e μ T : ℝ) (b f : Fields) : Prop where
  pos : 0 < T
  regular : RegularFields f
  periodic : PeriodicFields f
  eq : SliceEq f b
  law : VariationalLaw κ e μ T f

theorem construct (ht : 0 < T) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (H : Approximation κ e μ T b a) :
    ∃ (f : Fields) (τ : ℝ), τ ≤ T ∧ Development κ e μ τ b f := by
  let v := projected (limField (seqJet a))
  have V (z) : Tendsto (fun n => fieldValue (a n) z) tailFilter (𝓝 (v z)) :=
    (H.bounds.point z).fst_nhds
  have E (x) : v (0,x) = fieldValue b (0,x) :=
    tendsto_nhds_unique (V (0,x)) ((H.trace x).mono_left tail_le)
  have P : FieldPeriodic v := by
    intro t x y hxy
    exact tendsto_nhds_unique ((V (t,x)).congr'
      (Eventually.of_forall fun n => field_periodic (H.periodic n) t x y hxy)) (V (t,y))
  have C : ∀ x : Spatial, (v (0,x)).1.1 ∈ admissibleConfigs := by
    intro x
    rw [E]
    exact ha x
  obtain ⟨f,hf,pf,_,W⟩ := regularize_germ v H.bounds.limit.fst P C
  obtain ⟨δ,p,Q⟩ := Metric.eventually_nhds_iff.mp W
  let τ := min T (δ/2)
  have pos : 0 < τ := lt_min ht (by positivity)
  have eq : SliceEq f b := fun x => (W.self_of_nhds x).trans (E x)
  refine ⟨f,τ,min_le_left _ _,pos,hf,pf,eq,(variational_iff κ e μ f hf pf τ).mpr ?_⟩
  intro t h x
  have S : t ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h.1]
    exact lt_of_le_of_lt (h.2.trans (min_le_right _ _)) (by linarith)
  have Y : fieldValue f =ᶠ[𝓝 (t,x)] v := by
    have B : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (t,x)) (𝓝 t) := continuous_fst.continuousAt
    filter_upwards [B.eventually (eventually_mem_set.mpr (isOpen_ball.mem_nhds S))] with z hz
    exact Q hz z.2
  exact pass_flow H.bounds H.regular hf Y (H.error t ⟨h.1,h.2.trans (min_le_left _ _)⟩ x)

theorem Development.approx (L : Development κ e μ T b f) :
    Approximation κ e μ T b (fun _ => f) := by
  refine ⟨fun _ => L.regular,fun _ => L.periodic,⟨fun _ => prolong_smooth L.regular,?_⟩,?_,?_⟩
  · intro k z
    have D : ContDiff ℝ k (prolong f) := contDiff_infty.mp (prolong_smooth L.regular) k
    have C := D.continuous_iteratedFDeriv'
    obtain ⟨K,B⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn C.continuousOn
    exact ⟨K,Eventually.of_forall fun _ y hy => B y (ball_subset_closedBall hy)⟩
  · intro x
    rw [← L.eq x]
    exact tendsto_const_nhds
  · intro t h x
    have H := (variational_iff κ e μ f L.regular L.periodic T).mp L.law t h x
    simp only [H,flow,sub_self]
    exact tendsto_const_nhds

theorem smooth_iff (κ e μ : ℝ) (b : Fields)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    (∃ (f : Fields) (T : ℝ), Development κ e μ T b f) ↔
    ∃ T > 0, ∃ a : ℕ → Fields, Approximation κ e μ T b a := by
  constructor
  · rintro ⟨f,T,L⟩
    exact ⟨T,L.pos,_,L.approx⟩
  · rintro ⟨T,p,a,H⟩
    obtain ⟨f,τ,_,L⟩ := construct p ha H
    exact ⟨f,τ,L⟩

#print axioms smooth_iff
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
