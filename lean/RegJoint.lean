import RegJointBase
import RegSeed
import RegRefRate
import RegPath

/-! Uniform step bounds and exact accepted histories for the original
Gauss correction. The two refinement thresholds are independent. The
seed is chosen once for all shorter slabs, before choosing a time mesh. -/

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
open Algebra
variable {κ e μ T A : ℝ} {b f : Fields} {seed : Seed}

/-- The extra spatial estimate is required only at time zero. -/
theorem regular_limit {s : ℕ} (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f)
    (B F : ℝ) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (good : ∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧
      primaryMomentum (seed n) = 0 ∧
      observedRms (moves n) (spacing n) (seed n - samplePhase f n 0) ≤ B * spacing n^2)
    (edges : ∀ᶠ n in atTop, ∀ i, observedRms (moves n) (spacing n)
      (Selector.translate (Repair.ProductWords.axis (n+1) i) (seed n - samplePhase f n 0) -
        (seed n - samplePhase f n 0)) ≤ F * spacing n ^ 3) :
    BranchLimit κ e μ T b f seed ∧ SelectedLimit κ e μ T b f seed ∧
    RegularJoint κ e μ T b f seed := by
  have bl := (choice_joint ord hk he S near B hB good).limit he S
  refine ⟨bl,bl.select hk he S.pos,?_⟩
  have law := (variational_iff κ e μ f S.regular S.periodic T).mp S.law
  obtain ⟨V,hpV,hqV,_,E⟩ :=
    reg_ref_solution_rate s κ e μ T hk he ord f S.regular S.periodic law near B hB
  obtain ⟨H,hH,r,d,exist⟩ := regular_path hk he S.pos hF hpV hqV E
  obtain ⟨m,ready⟩ := eventually_atTop.1 (good.and edges)
  refine RegularJoint.of_runs (V := V) hk he S.pos bl ⟨H,hH,max r m,d,?_⟩
  intro n hn N hN
  obtain ⟨rn,mn⟩ := max_le_iff.mp hn
  obtain ⟨init,inc⟩ := ready n mn
  exact exist n rn N hN (seed n) inc init.2.2

/-- All seeds satisfying the original correction predicate are covered.
No pointwise regularity, symmetry or step restriction is imposed. -/
theorem Corrected.regular {s : ℕ} (init : Corrected e b A seed)
    (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f) :
    BranchLimit κ e μ T b f seed ∧ SelectedLimit κ e μ T b f seed ∧
    RegularJoint κ e μ T b f seed := by
  obtain ⟨F,hF,inc⟩ := init.edges S
  refine regular_limit ord hk he S near (Real.sqrt A) F (Real.sqrt_nonneg _) hF ?_ inc
  filter_upwards [init.control S] with n hn
  exact ⟨hn.1,hn.2.1,hn.2.2.2⟩

/-- A common physical solution and existence time for every original
correction of a smooth constrained datum. Constants and thresholds may
depend on the correction and on the chosen final time. -/
theorem general_regular_all (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = d j) ∧
        (∃ (A : ℝ) (seed : Seed), Corrected e (initial d) A seed) ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          ∀ (A : ℝ) (seed : Seed), Corrected e (initial d) A seed →
            BranchLimit κ e μ t (initial d) f seed ∧
            SelectedLimit κ e μ t (initial d) f seed ∧
            RegularJoint κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := short_near s
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  refine ⟨T,f,hT,eq,corrected_seed he S,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  exact ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,
    fun _ _ init => init.regular ord hk he W a⟩

theorem general_regular (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          SelectedLimit κ e μ t (initial d) f seed ∧
          RegularJoint κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := general_regular_all s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨T,f,pT,eq,⟨A,u,init⟩,run⟩ := start κ e μ hk he d hd hp ha hc sm
  exact ⟨T,f,A,u,pT,eq,init,fun t ht => ⟨(run t ht).1,((run t ht).2 A u init).2⟩⟩

#print axioms regular_limit
#print axioms Corrected.regular
#print axioms general_regular_all
#print axioms general_regular
end EMKG.Full.Geometry.Charged.Jets.Cauchy
