import ChooseDynamics

/-! No numerical trajectory or prior solution is assumed. The seed precedes the
time horizon, the grid thresholds and the choice of algebraic solver. -/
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

theorem choice_from_constraints (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          ChoiceJoint κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := short_near s
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  obtain ⟨A,seed,init⟩ := corrected_seed he S
  refine ⟨T,f,A,seed,hT,eq,init,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  refine ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,
    choice_joint ord hk he W a (Real.sqrt A) (Real.sqrt_nonneg _) ?_⟩
  filter_upwards [init.control S] with n hn
  exact ⟨hn.1,hn.2.1,hn.2.2.2⟩

/-- Same curved magnetic data and unit-scalar projection as in the
independent test. The step count need not depend on the grid size. -/
theorem choice_magnetic :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧
        ChoiceJoint 1 2 1 t magneticData f (initialGrid 2 magneticData) := by
  obtain ⟨init,R,f,hR,eq,slabs⟩ := curved_joint
  have S := (slabs R ⟨hR,le_rfl⟩).joined.actual
  obtain ⟨δ,hδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (S.eq x)).trans config_flat
  obtain ⟨T,hT,le,near⟩ := start hR S.regular S.periodic (flat_small 4 hδ.le cfg)
  have ig := (slabs R ⟨hR,le_rfl⟩).cells
  obtain ⟨unit,_⟩ := ig
  obtain ⟨B,hB,good⟩ := projected_start unit S.eq
  refine ⟨init,T,f,hT,eq,fun t ht => ?_⟩
  have m := slabs t ⟨ht.1,ht.2.trans le⟩
  obtain ⟨a⟩ := near t ht
  refine ⟨m,choice_joint (by decide : 4 ≤ 4) one_ne_zero (by norm_num) m.joined.actual a B hB ?_⟩
  filter_upwards [good] with n hn
  refine ⟨unit.exactGauss n,?_,hn⟩
  exact primary_initial S.eq (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1) 2 n

#print axioms choice_from_constraints
#print axioms choice_magnetic
end EMKG.Full.Geometry.Charged.Jets.Cauchy
