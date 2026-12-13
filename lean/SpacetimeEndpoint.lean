import HyperUnique
import OrbitRepresentative

/-! Local uniqueness, geometric reconstruction and constraints from pointwise
admissibility. No common convex chart enters this endpoint. -/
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

open Subsidiary

structure Spacetime (κ e μ T : ℝ) (b f : Fields) : Prop
    extends Development κ e μ T b f where
  timelike : ∀ t ∈ Icc 0 T, ∀ x : Spatial, f.X (t,x) ∈ admissibleConfigs
  constraints : ConstraintsOn κ e μ T f
  covariant : Covariant κ e μ T f
  homogeneous : ∀ i j k z, md i (faraday (Bridge.potential f)) z j k +
    md j (faraday (Bridge.potential f)) z k i + md k (faraday (Bridge.potential f)) z i j = 0
  unique : ∀ (g : Fields) (S : ℝ), 0 < S → RegularFields g → PeriodicFields g →
    SliceEq g b → VariationalLaw κ e μ S g →
    ∀ t ∈ Icc 0 (min T S), ∀ x : Spatial, fieldValue f (t,x) = fieldValue g (t,x)

theorem Development.spacetime (D : Development κ e μ T b f)
    (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ∃ τ ∈ Ioc 0 T, Spacetime κ e μ τ b f := by
  have K (x : Spatial) : f.X (0,x) ∈ admissibleConfigs := by
    have X : f.X (0,x) = b.X (0,x) := congrArg (fun u => u.1.1) (D.eq x)
    rw [X]; exact ha x
  have O := Hyper.open_times (Hyper.vars_smooth e D.regular).continuous
    (Hyper.vars_periodic e D.regular D.periodic)
  obtain ⟨r,hr,B⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (O.mem_nhds (x:=0) K))
  let τ := min T r
  have p : τ ∈ Ioc 0 T := ⟨lt_min D.pos hr,min_le_left _ _⟩
  have R : Development κ e μ τ b f :=
    ⟨p.1,D.regular,D.periodic,D.eq,smaller_law p.2 D.law⟩
  have A (t) (h : t ∈ Icc 0 τ) (x : Spatial) : f.X (t,x) ∈ admissibleConfigs :=
    B ⟨h.1,h.2.trans (min_le_right _ _)⟩ x
  have C := R.reconstruct hk he hb ha init
  refine ⟨τ,p,R,A,C.1,C.2,faraday_closed (temporalPotential_smooth D.regular.A),?_⟩
  intro g S hs hg pg E L
  exact Hyper.hamiltonian_unique hk (le_min p.1.le hs.le) D.regular D.periodic hg pg
    (fun x => (D.eq x).trans (E x).symm) (smaller_law (min_le_left _ _) R.law)
    (smaller_law (min_le_right _ _) L)
    (fun t h => A t ⟨h.1,h.2.trans (min_le_left _ _)⟩)

theorem trial_spacetime (hk : κ ≠ 0) (he : e ≠ 0) (hb : RegularFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    Trials κ e μ b ↔ ∃ T f, Spacetime κ e μ T b f := by
  rw [trials_iff κ e μ b ha]
  constructor
  · rintro ⟨f,T,D⟩
    obtain ⟨τ,_,S⟩ := D.spacetime hk he hb ha init
    exact ⟨τ,f,S⟩
  · rintro ⟨T,f,S⟩
    exact ⟨f,T,S.toDevelopment⟩

theorem general_spacetime (pde : TorusCauchy) (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) :
    ∃ T f, Spacetime κ e μ T b f := by
  obtain ⟨f,T,D⟩ := Hyper.smooth_development pde hk e μ hb hp ha
  obtain ⟨τ,_,S⟩ := D.spacetime hk he hb ha init
  exact ⟨τ,f,S⟩

theorem orbit_spacetime (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (hp : PeriodicFields b)
    (ha : ∀ x : Spatial, b.X (0,x) ∈ admissibleConfigs)
    (init : ∀ x : Spatial, gravityZero κ e μ b (0,x) ∧ primaryZero b (0,x) ∧
      continuumGauss e b (0,x) = 0) (a : AnalyticRepresentative e b) :
    ∃ T f, Spacetime κ e μ T b f := by
  obtain ⟨f,T,D⟩ := representative_development κ e μ hb hp ha a
  obtain ⟨τ,_,S⟩ := D.spacetime hk he hb ha init
  exact ⟨τ,f,S⟩

#print axioms general_spacetime
#print axioms trial_spacetime
#print axioms orbit_spacetime
end EMKG.Full.Geometry.Charged.Jets.SmoothLimit
