import RegUnitEdge
import RegEnd

/-! The older unit-scalar projection changes only scalar momentum.
It need not have the form of a Poisson repair. Both initializations
are covered on the same spacetime and every shorter positive slab. -/

noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Selector
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
open Repair.Midpoint.Gauge (dot)
open Repair.ProductWords (axis)
open Algebra
variable {κ e μ T : ℝ} {b f : Fields}

theorem projected_independent {s : ℕ} (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f)
    (unit : ∀ x ∈ cube, dot (b.φ (0,x)) (b.φ (0,x)) = 1) :
    Independent κ e μ T b f (initialGrid e b) := by
  have zero (x : Spatial) (_ : x ∈ cube) := (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ x).2.2
  have one (x : Spatial) (hx : x ∈ cube) : dot (f.φ (0,x)) (f.φ (0,x)) = 1 := by
    have eq : f.φ (0,x) = b.φ (0,x) := congrArg (fun w => w.2.1.2) (S.eq x)
    rw [eq]
    exact unit x hx
  have init := unit_initialization he f S.regular S.periodic zero one
  have eq : initialGrid e f = initialGrid e b := by
    funext n
    unfold initialGrid
    rw [S.eq.samples]
  rw [← eq]
  obtain ⟨A,hA,start⟩ := projected_start init (show SliceEq f f from fun _ => rfl)
  obtain ⟨F,hF,inc⟩ := initialGrid_edges e f S.regular S.periodic zero
  have joint : RegularJoint κ e μ T b f (initialGrid e f) := by
    refine (regular_limit (seed := initialGrid e f) ord hk he S near A F hA hF ?_ inc).2.2
    filter_upwards [start] with n hn
    exact ⟨init.exactGauss n,primary_initial (show SliceEq f f from fun _ => rfl)
      (fun x => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ x).2.1) e n,hn⟩
  have slope := seed_slopes (seed := initialGrid e f) ord hk he S near hA hF start inc
  exact ⟨joint,slope,slope.centered S.pos S.regular S.periodic,joint.uniform,joint.unique⟩

theorem both_initializations (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = d j) ∧
        (∃ (A : ℝ) (seed : Seed), Corrected e (initial d) A seed) ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          (∀ (A : ℝ) (seed : Seed), Corrected e (initial d) A seed →
            Independent κ e μ t (initial d) f seed) ∧
          ((∀ x ∈ cube, dot ((initial d).φ (0,x)) ((initial d).φ (0,x)) = 1) →
            Independent κ e μ t (initial d) f (initialGrid e (initial d))) := by
  obtain ⟨δ,pδ,start⟩ := short_near s
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  refine ⟨T,f,hT,eq,corrected_seed he S,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  exact ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,
    fun _ _ init => init.independent ord hk he W a,projected_independent ord hk he W a⟩

#print axioms projected_independent
#print axioms both_initializations
end EMKG.Full.Geometry.Charged.Jets.Cauchy
