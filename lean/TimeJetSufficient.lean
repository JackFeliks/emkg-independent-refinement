import TimeJetSeries
import TimeJetSpatialTaylor
import TimeJetNecBound
import TimeJetExtend
import TimeJetAll

/-! Reconstruction from mixed-derivative estimates solely along the initial torus.
The analytic sum may be distinct from the original smooth representative. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

variable {κ e μ : ℝ} {f b : Fields}

theorem initial_patches (hf : RegularFields f) (h : InitialBound f) :
    SeriesPatches (fun n (x : Spatial) => D n (fieldValue f) (0,x)) := by
  intro x hx
  obtain ⟨δ,C,R,d,c,r,bf⟩ := h x hx
  let z : SpaceTime := (0,x)
  let p := normalized (fieldValue f) z
  have rad : 0 < p.radius := normalized_radius r (bf x (by simpa using d))
  refine ⟨p,rad,?_⟩
  let v (w : SpaceTime) := p.sum (w - z)
  have ps := centered_series p z rad
  have an : AnalyticAt ℝ v z := ⟨p,p.radius,ps⟩
  obtain ⟨g,hg,E⟩ := extend_germ an
  have ag : AnalyticAt ℝ g z := an.congr E.symm
  obtain ⟨ε,A,S,e₀,a,s,bg⟩ := analytic_bound ag
  have U (n : ℕ) : iteratedFDeriv ℝ n (fieldValue f) z = iteratedFDeriv ℝ n g z :=
    (normalized_jet (field_smooth hf) ps n).trans (E.iteratedFDeriv ℝ n).self_of_nhds.symm
  have B (y : Spatial) (hy : ‖y-x‖ < min δ ε) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fieldValue f) (0,y)‖ ≤ max C A * (max R S)^n * (n.factorial:ℝ) := by
    refine (bf y (lt_min_iff.mp hy).1 n).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  have K (y : Spatial) (hy : ‖y-x‖ < min δ ε) (n : ℕ) :
      ‖iteratedFDeriv ℝ n g (0,y)‖ ≤ max C A * (max R S)^n * (n.factorial:ℝ) := by
    have H : ‖(0,y)-z‖ < ε := by
      simpa [z,Prod.norm_def] using (lt_min_iff.mp hy).2
    refine (bg _ H n).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _
  obtain ⟨ρ,hρ,q⟩ := spatial_contact (field_smooth hf) hg (lt_min d e₀)
    (lt_max_of_lt_left c) (lt_max_of_lt_left r) U B K
  filter_upwards [germ_slice (x:=x) hg E, Metric.ball_mem_nhds x hρ] with y H hy
  intro n
  have Dg := (H n).trans (q y (by simpa [Metric.mem_ball,dist_eq_norm] using hy) n).symm
  simpa only [v,z,Prod.mk_sub_mk,sub_zero] using Dg

theorem analytic_reconstruction (h : ∀ n : ℕ, Approx κ e μ b n f)
    (bounds : FiniteBound κ e μ b) :
    ∃ g : Fields, (∀ n : ℕ, Approx κ e μ b n g) ∧
      (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) ∧
      (∀ n, Contact n (fieldValue g) (fieldValue f)) := by
  have patches := initial_patches (h 0).regular ((initial_bound_iff_finite h).mpr bounds)
  have per (n : ℕ) : FieldPeriodic (fun z : SpaceTime => D n (fieldValue f) (0,z.2)) :=
    fun _ x y hxy => periodic_D (field_smooth (h 0).regular)
      (field_periodic (h 0).periodic) n 0 x y hxy
  obtain ⟨v,hv,pv,av,q⟩ := realize_patches per patches
  have c (n : ℕ) : Contact n v (fieldValue f) := fun k _ x => q k x
  have A (x : Spatial) : (v (0,x)).1.1 ∈ admissibleConfigs := by
    rw [(c 1).start x]
    exact (h 0).good _
  obtain ⟨g,hg,pg,ag,E⟩ := regularize_germ v hv pv A
  have cg (n : ℕ) := (contact_of_germ E n).trans (c n)
  refine ⟨g,fun n => (h n).transfer hg pg ag (cg _),?_,cg⟩
  intro x hx
  apply (av x hx).congr
  have H : Tendsto (Prod.fst : SpaceTime → ℝ) (𝓝 (0,x)) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [H.eventually E] with z hz
  exact (hz z.2).symm

theorem analytic_existence_iff (κ e μ : ℝ) (b : Fields) (hb : RegularFields b)
    (hp : PeriodicFields b) (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs) :
    FiniteBound κ e μ b ↔
      ∃ (g : Fields) (T : ℝ), 0 < T ∧ RegularFields g ∧ PeriodicFields g ∧ SliceEq g b ∧
        (∀ x ∈ cube, AnalyticAt ℝ (fieldValue g) (0,x)) ∧ VariationalLaw κ e μ T g := by
  constructor
  · intro bounds
    obtain ⟨f,h⟩ := all_orders κ e μ b hb hp ha
    obtain ⟨g,q,a,_⟩ := analytic_reconstruction h bounds
    obtain ⟨T,t,L⟩ := analytic_germ_law (q 0).regular (q 0).periodic (fun n => (q n).solves) a
    exact ⟨g,T,t,(q 0).regular,(q 0).periodic,(q 0).initial,a,L⟩
  · rintro ⟨g,T,t,s,p,eq,a,L⟩
    exact necessary_finite_bound t s p eq L a

#print axioms analytic_existence_iff
end EMKG.Full.Geometry.Charged.Jets
