import DataSmall
import SlabRestrict
import GaussJoint

/-! No continuum solution input. The first ten data components determine
the spectral test. The Cauchy theorem supplies one smooth development.
The same field works on every shorter positive slab. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}

open Repair.Midpoint.Gauge (dot)

structure Joined (κ e μ T : ℝ) (b f : Fields) : Prop where
  actual : Spacetime κ e μ T b f
  canonical : ContinuumLaw κ e μ T f
  limit : JointLimit κ e μ T f
  projected : (∀ x ∈ cube, dot (b.φ (0,x)) (b.φ (0,x)) = 1) →
    ProjectedJoint κ e μ T b f

theorem join_near (he : e ≠ 0) (hb : RegularFields b) (pb : PeriodicFields b)
    (hk : κ ≠ 0) (S : Spacetime κ e μ T b f)
    {s : ℕ} (ord : 4 ≤ s) (a : Family.NearFlat s T f) :
    Joined κ e μ T b f := by
  have law := (variational_iff κ e μ f S.regular S.periodic T).mp S.law
  have joint : JointLimit κ e μ T f :=
    full_slab_limit s κ e μ T hk he ord S.pos f S.regular S.periodic law a
  exact ⟨S,law,joint,fun unit => joint_projected he S hb pb unit joint⟩

theorem flat_joined (hk : κ ≠ 0) (he : e ≠ 0)
    (hb : RegularFields b) (pb : PeriodicFields b)
    (S : Spacetime κ e μ T b f) (conf : ∀ x, b.X (0,x) = Length.flatX) :
    ∃ r : ℝ, 0 < r ∧ r ≤ T ∧ ∀ t ∈ Ioc 0 r, Joined κ e μ t b f := by
  obtain ⟨δ,pδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (S.eq x)).trans (conf x)
  obtain ⟨r,hr,le,near⟩ := start S.pos S.regular S.periodic (flat_small 4 pδ.le cfg)
  refine ⟨r,hr,le,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  exact join_near he hb pb hk (spacetime_restrict S ht.1 (ht.2.trans le)) le_rfl a

/-- Starting with a single periodic map of space, with no supplied
solution, grid sequence, projection accuracy, or propagation assumption. -/
theorem joint_cauchy (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ x, (d x).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ x, fieldValue f (0,x) = d x) ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f := by
  obtain ⟨δ,hδ,start⟩ := short_near s
  refine ⟨δ,hδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  refine ⟨T,f,hT,eq,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  exact join_near he (initial_regular hd ha) (initial_periodic hp) hk
    (spacetime_restrict S ht.1 (ht.2.trans le)) ord a

#print axioms join_near
#print axioms flat_joined
#print axioms joint_cauchy
end EMKG.Full.Geometry.Charged.Jets.Cauchy
