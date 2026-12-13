import AxisLimit
import WaveMagnetic

/-! No regularity assumption on an evolving discrete state. The original
curved magnetic example, with its Gauss-projected start, has a unique
accepted solution at every node and independent refinement cutoffs. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

open Subsidiary

theorem magnetic_exact :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      (∀ x, 1 ≤ normalMatterEnergy 2 1 f (0,x)) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧
        BranchLimit 1 2 1 t magneticData f (initialGrid 2 magneticData) ∧
        SelectedLimit 1 2 1 t magneticData f (initialGrid 2 magneticData) ∧
        ExactJoint 1 2 1 t magneticData f (initialGrid 2 magneticData) 1 := by
  obtain ⟨init,R,f,hR,eq,slabs⟩ := curved_joint
  have S := (slabs R ⟨hR,le_rfl⟩).joined.actual
  obtain ⟨δ,hδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (S.eq x)).trans config_flat
  obtain ⟨T,hT,le,near⟩ := start hR S.regular S.periodic (flat_small 4 hδ.le cfg)
  obtain ⟨unit,_⟩ := (slabs R ⟨hR,le_rfl⟩).cells
  obtain ⟨B,hB,good⟩ := projected_start unit S.eq
  refine ⟨init,T,f,hT,eq,magnetic_energy S,fun t ht => ?_⟩
  have m := slabs t ⟨ht.1,ht.2.trans le⟩
  obtain ⟨a⟩ := near t ht
  refine ⟨m,axis_limit (by decide : 4 ≤ 4) one_ne_zero (by norm_num)
    m.joined.actual a B hB ?_ (Eventually.of_forall magnetic_axis)⟩
  filter_upwards [good] with n hn
  refine ⟨unit.exactGauss n,?_,hn⟩
  exact primary_initial S.eq (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1) 2 n

/-- Smooth spatial constraints and the usual initial tests. Only the
seed must be invariant. The conclusion also applies to competing roots
that are not assumed to be translates of a reduced solution. -/
theorem axes_from_constraints (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = d j) ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
        ∀ (seed : Seed) (a : Fin 3) (A : ℝ), 0 ≤ A →
          (∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧ primaryMomentum (seed n) = 0 ∧
            observedRms (moves n) (spacing n) (seed n - samplePhase (initial d) n 0) ≤ A * spacing n^2) →
          (∀ᶠ n in atTop, Selector.AxisInvariant a (seed n)) →
          ExactJoint κ e μ t (initial d) f seed a := by
  obtain ⟨δ,pδ,start⟩ := short_near s
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  refine ⟨T,f,hT,eq,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  refine ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,?_⟩
  intro seed i A hA good sym
  refine (axis_limit ord hk he W a A hA ?_ sym).2.2
  filter_upwards [good] with n hn
  rw [W.eq.samples n]
  exact hn

#print axioms magnetic_exact
#print axioms axes_from_constraints
end EMKG.Full.Geometry.Charged.Jets.Cauchy
