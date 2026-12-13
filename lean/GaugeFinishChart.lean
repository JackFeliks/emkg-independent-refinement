import GaugeFinishTrace

/-! A common admissible chart at time zero suffices for the ordinary
sampled limit and uniqueness against smooth periodic competitors.
The independently corrected exact-Gauss sequence uses the unit initial
scalar condition from the projection theorem. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical
open scoped Matrix ContDiff
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open Set Filter ConstraintContact
open scoped Topology
variable {κ e μ T : ℝ} {b f : Fields}

structure GridEMKG (κ e μ : ℝ) (b f : Fields) (T : ℝ) : Prop
    extends LocalEMKG κ e μ b f T where
  chart : SliceDevelopment κ e μ T b f
  sampled : ∃ U, PhaseConclusion U κ e μ T f
  projected : (∀ x ∈ cube, Repair.Midpoint.Gauge.dot (b.φ (0,x)) (b.φ (0,x)) = 1) →
    ProjectedLimit κ e μ T b f
  unique : ∀ (g : Fields) (S : ℝ), 0 < S → RegularFields g → PeriodicFields g →
    SliceEq g b → VariationalLaw κ e μ S g →
    (∀ t ∈ Icc 0 (min T S), ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x)) ∧
      ConstraintsOn κ e μ (min T S) g

theorem LocalEMKG.smooth_unique (L : LocalEMKG κ e μ b f T) (hk : κ ≠ 0) (he : e ≠ 0)
    (chart : SliceDevelopment κ e μ T b f) (g : Fields) (S : ℝ) (hs : 0 < S)
    (hg : RegularFields g) (pg : PeriodicFields g) (eg : SliceEq g b)
    (law : VariationalLaw κ e μ S g) :
    (∀ t ∈ Icc 0 (min T S), ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x)) ∧
      ConstraintsOn κ e μ (min T S) g := by
  obtain ⟨A,ho,hc,had,cover⟩ := chart.2.2.2
  have C : SliceCharts (min S T) f := fun t h =>
    ⟨A,ho,hc,fun _ a => had _ a,cover t ⟨h.1,h.2.le.trans (min_le_right _ _)⟩⟩
  have E := smooth_slab_unique hk he hg L.hf pg L.hp
    (fun x => (eg x).trans (L.eq x).symm) law L.law C
  rw [min_comm] at E
  refine ⟨fun t h x => (E t h x).symm,constraints_on_of_pointwise (lt_min L.ht hs) hg ?_⟩
  intro t h x
  obtain ⟨H,P,G⟩ := L.constraints.actual t ⟨h.1,h.2.trans (min_le_left _ _)⟩ x
  obtain ⟨a,b,c⟩ := constraint_slice_transfer κ e μ hg L.hf (E t h) x
  exact ⟨a.mpr H,b.mpr P,c.trans G⟩

theorem LocalEMKG.chart (L : LocalEMKG κ e μ b f T)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A) :
    ∃ τ ∈ Ioc 0 T, SliceDevelopment κ e μ τ b f := by
  have incl : ({0} : Set ℝ) ×ˢ cube ⊆ f.X ⁻¹' A := by
    rintro ⟨t,x⟩ ⟨(rfl : t=0),hx⟩
    have H : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (L.eq x)
    change f.X (0,x) ∈ A
    rw [H]
    exact cover x hx
  obtain ⟨I,U,hI,_,hi,hu,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage L.hf.X.continuous) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  have R : SlabRegular univ f :=
    ⟨fun _ _ => L.hf.X.contDiffAt,fun _ _ => L.hf.P.contDiffAt,
     fun i _ _ => (L.hf.A i).contDiffAt,fun _ _ => L.hf.φ.contDiffAt,
     fun i _ _ => (L.hf.E i).contDiffAt,fun _ _ => L.hf.p.contDiffAt,
     fun z _ => L.hf.det z,fun z _ => L.hf.lapse z⟩
  have P : SlabPeriodic univ f :=
    ⟨fun t _ => L.hp.X t,fun t _ => L.hp.P t,fun i t _ => L.hp.A i t,
     fun t _ => L.hp.φ t,fun i t _ => L.hp.E i t,fun t _ => L.hp.p t⟩
  refine ⟨min T r,⟨lt_min L.ht hr,min_le_left _ _⟩,L.eq,smaller_law (min_le_left _ _) L.law,
    ⟨univ,isOpen_univ,convex_univ,subset_univ _,R,P⟩,A,ho,hc,fun _ a => had a,?_⟩
  exact fun _ h _ hx => inc ⟨hsub ⟨h.1,h.2.trans (min_le_right _ _)⟩,hu hx⟩

theorem chart_of_closed (hk : κ ≠ 0) (he : e ≠ 0)
    (B : ∀ f, RegularFields f → PeriodicFields f → BareClosed κ e μ f)
    (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), GridEMKG κ e μ b f T := by
  have ha (x : Spatial) : b.X (0,x) ∈ admissibleConfigs := by
    obtain ⟨y,hy,hxy⟩ := periodic_representative x
    rw [hp.X 0 x y hxy]
    exact had (cover y hy)
  obtain ⟨f,T,L⟩ := trace_of_closed hk he B hb hp ha init a
  obtain ⟨τ,p,C⟩ := L.chart ho hc had cover
  have R := L.smaller p
  exact ⟨f,τ,R,C,phase_of_chart hk he p.1.le C,
    fun u => projected_limit hk he p.1.le hb hp (fun x _ => (init x).2.2) u C,
    R.smooth_unique hk he C⟩

theorem zero_shift_of_closed (hk : κ ≠ 0) (he : e ≠ 0)
    (B : ∀ f, RegularFields f → PeriodicFields f → BareClosed κ e μ f)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (pd : ∀ x ∈ cube, (q (b.X (0,x))).PosDef)
    (zero : ∀ x ∈ cube, shift (b.X (0,x)) = 0)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticTrace b) :
    ∃ (f : Fields) (T : ℝ), GridEMKG κ e μ b f T := by
  have K : IsCompact ((fun x : Spatial => b.X (0,x)) '' cube) :=
    isCompact_Icc.image (hb.X.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨A,ho,hc,had,cover⟩ := compact_zeroShift_chart K
    (by rintro _ ⟨x,hx,rfl⟩; exact pd x hx) (by rintro _ ⟨x,_,rfl⟩; exact hb.lapse (0,x))
    (by rintro _ ⟨x,hx,rfl⟩; exact zero x hx)
  exact chart_of_closed hk he B hb hp ho hc had (fun x hx => cover ⟨x,hx,rfl⟩) init a

/-- Exact grid Gauss even for traces with scalar zeros, using the
quadrature and electric Poisson correction. This is a separate sequence
from the unadjusted sample and from the pointwise unit-field projection. -/
theorem GridEMKG.gaussLimit (L : GridEMKG κ e μ b f T) (hk : κ ≠ 0) (he : e ≠ 0) :
    ∃ U, ConstrainedConclusion U κ e μ T f := by
  obtain ⟨_,law,⟨I,ho,hc,hi,hf,hp⟩,S,hs,hv,had,hx⟩ := L.chart
  exact emkg_constrained_limit κ e μ T hk he L.ht.le I ho hc hi f hf hp law S hs hv had hx
    (fun x _ => (L.constraints.actual 0 ⟨le_rfl,L.ht.le⟩ x).2.2)

#print axioms GridEMKG.gaussLimit
#print axioms chart_of_closed
#print axioms zero_shift_of_closed
end EMKG.Full.Geometry.Charged.Jets.ADM
