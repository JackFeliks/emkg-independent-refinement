import ZeroHamiltonian

/-! The projected lattice limit for general analytic traces on the initial torus.
A single admissible comparison chart is only required at the initial time.
A uniform neighborhood of any positive zero-shift profile supplies such a chart. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {κ e μ T : ℝ} {b f : Fields}

theorem AnalyticLimit.trace (h : AnalyticLimit κ e μ b) : AnalyticTrace b := by
  obtain ⟨_,_,_,_,_,eq,a,_⟩ := h.exists_solution
  exact trace_of_germ eq a

private theorem initial_chart_development (ht : 0 < T) (hf : RegularFields f)
    (pf : PeriodicFields f) (eq : SliceEq f b) (law : VariationalLaw κ e μ T f)
    {S : Set V} (ho : IsOpen S) (hc : Convex ℝ S) (had : S ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ S) :
    ∃ τ ∈ Ioc 0 T, SliceDevelopment κ e μ τ b f := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ f.X ⁻¹' S := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),hx⟩
    have H : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (eq x)
    change f.X (0,x) ∈ S
    rw [H]
    exact cover x hx
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage hf.X.continuous) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  have reg : SlabRegular univ f :=
    ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
     fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
     fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  have per : SlabPeriodic univ f :=
    ⟨fun t _ => pf.X t,fun t _ => pf.P t,fun i t _ => pf.A i t,fun t _ => pf.φ t,
     fun i t _ => pf.E i t,fun t _ => pf.p t⟩
  refine ⟨min T r,⟨lt_min ht hr,min_le_left _ _⟩,eq,
    fun t h => law t ⟨h.1,h.2.trans (min_le_left _ _)⟩,
    ⟨univ,isOpen_univ,convex_univ,subset_univ _,reg,per⟩,S,ho,hc,fun _ h => had h,?_⟩
  exact fun _ h _ hx => inc ⟨hsub ⟨h.1,h.2.trans (min_le_right _ _)⟩,hu hx⟩

/-- All inputs are properties of the initial fields. The initial lapse and shift
may vary throughout the cube provided the configurations lie in the same chart. -/
theorem trace_limit_chart (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) {S : Set V} (ho : IsOpen S) (hc : Convex ℝ S)
    (had : S ⊆ admissibleConfigs) (cover : ∀ x ∈ cube, b.X (0,x) ∈ S)
    (hz : ∀ x ∈ cube, continuumGauss e b (0,x) = 0)
    (hu : ∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1)
    (a : AnalyticTrace b) : AnalyticLimit κ e μ b := by
  have ha (x : Spatial) : b.X (0,x) ∈ admissibleConfigs := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [hp.X 0 x y hxy]
    exact had (cover y hy)
  obtain ⟨v,h⟩ := all_orders κ e μ b hb hp ha
  obtain ⟨g,p,ag,_⟩ := analytic_reconstruction h (finite_of_trace hb h a)
  have r := (p 0).regular
  have q := (p 0).periodic
  obtain ⟨T,ht,L⟩ := analytic_germ_law r q (fun n => (p n).solves) ag
  obtain ⟨τ,hτ,dev⟩ := initial_chart_development ht r q (p 0).initial L ho hc had cover
  exact limit_of_germ p ag ⟨τ,hτ.1,dev.2.1,projected_limit hk he hτ.1.le hb hp hz hu dev⟩

theorem trace_limit_chart_iff (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) {S : Set V} (ho : IsOpen S) (hc : Convex ℝ S)
    (had : S ⊆ admissibleConfigs) (cover : ∀ x ∈ cube, b.X (0,x) ∈ S)
    (hz : ∀ x ∈ cube, continuumGauss e b (0,x) = 0)
    (hu : ∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1) :
    AnalyticTrace b ↔ AnalyticLimit κ e μ b :=
  ⟨trace_limit_chart hk he hb hp ho hc had cover hz hu,AnalyticLimit.trace⟩

/-- No common chart needs to be prescribed for a zero-shift initial slice. -/
theorem trace_limit_zero_shift (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (hp : PeriodicFields b) (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, shift (b.X (0,x)) = 0)
    (hz : ∀ x ∈ cube, continuumGauss e b (0,x) = 0)
    (hu : ∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1)
    (a : AnalyticTrace b) : AnalyticLimit κ e μ b := by
  let K := (fun x : Spatial => b.X (0,x)) '' cube
  have compact : IsCompact K :=
    isCompact_Icc.image (hb.X.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨S,ho,hc,had,cover⟩ := compact_zeroShift_chart compact
    (by rintro _ ⟨x,hx,rfl⟩; exact pd x hx) (by rintro _ ⟨x,_,rfl⟩; exact hb.lapse (0,x))
    (by rintro _ ⟨x,hx,rfl⟩; exact zero x hx)
  exact trace_limit_chart hk he hb hp ho hc had (fun x hx => cover ⟨x,hx,rfl⟩) hz hu a

/-- A fixed radius works for every analytic datum uniformly close to a given
zero-shift configuration profile. The time horizon may depend on the datum. -/
theorem trace_limit_near_zero_shift (X : Spatial → V) (hx : Continuous X)
    (pd : ∀ x ∈ cube, (q (X x)).PosDef) (pos : ∀ x ∈ cube, 0 < N (X x))
    (zero : ∀ x ∈ cube, shift (X x) = 0) :
    ∃ δ > 0, ∀ {κ e μ : ℝ} {b : Fields}, κ ≠ 0 → e ≠ 0 →
      RegularFields b → PeriodicFields b → (∀ x ∈ cube, dist (b.X (0,x)) (X x) ≤ δ) →
      (∀ x ∈ cube, continuumGauss e b (0,x) = 0) →
      (∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1) →
      (AnalyticTrace b ↔ AnalyticLimit κ e μ b) := by
  have compact : IsCompact (X '' cube) := isCompact_Icc.image hx
  obtain ⟨S,ho,hc,had,cover⟩ := compact_zeroShift_chart compact
    (by rintro _ ⟨x,h,rfl⟩; exact pd x h) (by rintro _ ⟨x,h,rfl⟩; exact pos x h)
    (by rintro _ ⟨x,h,rfl⟩; exact zero x h)
  obtain ⟨δ,hδ,sub⟩ := compact.exists_cthickening_subset_open ho cover
  refine ⟨δ,hδ,?_⟩
  intro κ e μ b hk he hb hp near hz hu
  apply trace_limit_chart_iff hk he hb hp ho hc had _ hz hu
  intro x h
  exact sub (mem_cthickening_of_dist_le _ (X x) δ _ ⟨x,h,rfl⟩ (near x h))

#print axioms trace_limit_chart_iff
#print axioms trace_limit_zero_shift
#print axioms trace_limit_near_zero_shift
end EMKG.Full.Geometry.Charged.Jets
