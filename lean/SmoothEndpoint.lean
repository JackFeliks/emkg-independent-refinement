import EinsteinFinish
import SmoothFinite

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.SmoothLimit
open Physical Set Filter Metric
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f b : Fields} {a : ℕ → Fields}
open ADM ADM.Bridge ConstraintContact

theorem Development.reconstruct (L : Development κ e μ T b f)
    (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ConstraintsOn κ e μ T f ∧ Covariant κ e μ T f := by
  have E (x) := constraint_slice_transfer κ e μ (a:=0) L.regular hb L.eq x
  have H : f.X (0,0) = b.X (0,0) := congrArg (fun u => u.1.1) (L.eq 0)
  have pd : (q (f.X (0,0))).PosDef := by rw [H]; exact (ha 0).1
  exact Bridge.reconstruct hk he L.pos L.regular L.periodic pd L.law
    (fun x => ⟨(E x).1.mpr (init x).1,(E x).2.1.mpr (init x).2.1,(E x).2.2.trans (init x).2.2⟩)

theorem Development.chart (L : Development κ e μ T b f)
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
    (ho.preimage L.regular.X.continuous) incl
  have H := hI.mem_nhds (singleton_subset_iff.mp hi)
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds H)
  have R : SlabRegular univ f :=
    ⟨fun _ _ => L.regular.X.contDiffAt,fun _ _ => L.regular.P.contDiffAt,
     fun i _ _ => (L.regular.A i).contDiffAt,fun _ _ => L.regular.φ.contDiffAt,
     fun i _ _ => (L.regular.E i).contDiffAt,fun _ _ => L.regular.p.contDiffAt,
     fun z _ => L.regular.det z,fun z _ => L.regular.lapse z⟩
  have P : SlabPeriodic univ f :=
    ⟨fun t _ => L.periodic.X t,fun t _ => L.periodic.P t,fun i t _ => L.periodic.A i t,
     fun t _ => L.periodic.φ t,fun i t _ => L.periodic.E i t,fun t _ => L.periodic.p t⟩
  refine ⟨min T r,⟨lt_min L.pos hr,min_le_left _ _⟩,L.eq,smaller_law (min_le_left _ _) L.law,
    ⟨univ,isOpen_univ,convex_univ,subset_univ _,R,P⟩,A,ho,hc,fun _ a => had a,?_⟩
  exact fun _ h _ hx => inc ⟨hsub ⟨h.1,h.2.trans (min_le_right _ _)⟩,hu hx⟩


theorem chart_admissible (hp : PeriodicFields b)
    {A : Set V} (had : A ⊆ admissibleConfigs) (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (x : Spatial) : b.X (0,x) ∈ admissibleConfigs := by
  obtain ⟨y,hy,hxy⟩ := periodic_representative x
  rw [hp.X 0 x y hxy]
  exact had (cover y hy)

def Combined (κ e μ : ℝ) (b : Fields) : Prop :=
  ∃ (f : Fields) (T : ℝ), SmoothGrid κ e μ b f T ∧ Covariant κ e μ T f

theorem Development.grid (L : Development κ e μ T b f)
    (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) : Combined κ e μ b := by
  obtain ⟨τ,p,D⟩ := L.chart ho hc had cover
  have R : Development κ e μ τ b f := ⟨p.1,L.regular,L.periodic,L.eq,smaller_law p.2 L.law⟩
  have C := R.reconstruct hk he hb (chart_admissible hp had cover) init
  exact ⟨f,τ,wave_grid hk he p.1 L.regular L.periodic D C.1,C.2⟩

theorem trial_solution (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    Trials κ e μ b ↔ Combined κ e μ b := by
  rw [trials_iff κ e μ b (chart_admissible hp had cover)]
  constructor
  · rintro ⟨f,T,L⟩
    exact L.grid hk he hb hp ho hc had cover init
  · rintro ⟨f,T,L,_⟩
    exact ⟨f,T,L.ht,L.hf,L.hp,L.eq,L.law⟩

theorem analytic_solution (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b) (hp : PeriodicFields b)
    {A : Set V} (ho : IsOpen A) (hc : Convex ℝ A) (had : A ⊆ admissibleConfigs)
    (cover : ∀ x ∈ cube, b.X (0,x) ∈ A)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (analytic : AnalyticTrace b) :
    Combined κ e μ b := by
  obtain ⟨f,T,L⟩ := wave_trace hk he hb hp (chart_admissible hp had cover) init analytic
  have D : Development κ e μ T b f := ⟨L.ht,L.hf,L.hp,L.eq,L.law⟩
  exact D.grid hk he hb hp ho hc had cover init

#print axioms analytic_solution
#print axioms trial_solution
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
