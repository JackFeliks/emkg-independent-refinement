import ScalePath
import SpeedSeparation

/-! The inverse square root is attained on convergent trajectories with
exactly determined accepted roots. The upper bound does not require CFL.
The same starts and Hamiltonian appear on both sides. -/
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

theorem sharp_magnetic :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧ BranchLimit 1 2 1 t magneticData f roughMagnetic ∧
        SelectedLimit 1 2 1 t magneticData f roughMagnetic ∧ Growth 1 2 1 t roughMagnetic ∧
        ∃ (U : Region) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ ∀ L : ℝ, 0 ≤ L →
          (∀ᶠ p in Refinement, t/(p.2:ℝ) ≤ c*spacing p.1 → RoughSelection U t L p.1 p.2) ∧
          ∀ᶠ n in atTop, ∀ᶠ N in atTop, RoughSelection U t L n N := by
  obtain ⟨init,R,f,hR,eq,slabs⟩ := curved_joint
  have S := (slabs R ⟨hR,le_rfl⟩).joined.actual
  obtain ⟨δ,hδ,start⟩ := short_near 4
  have cfg (x : Spatial) : f.X (0,x) = Length.flatX :=
    (congrArg (fun y => y.1.1) (S.eq x)).trans config_flat
  obtain ⟨T,hT,le,near⟩ := start hR S.regular S.periodic (flat_small 4 hδ.le cfg)
  obtain ⟨unit,_⟩ := (slabs R ⟨hR,le_rfl⟩).cells
  obtain ⟨B,hB,good⟩ := projected_start unit S.eq
  refine ⟨init,T,f,hT,eq,fun t ht => ?_⟩
  have m := slabs t ⟨ht.1,ht.2.trans le⟩
  obtain ⟨a⟩ := near t ht
  have data : ∀ᶠ n in atTop, (∀ j, rawGauss 2 (roughMagnetic n) j = 0) ∧
      primaryMomentum (roughMagnetic n) = 0 ∧ observedRms (moves n) (spacing n)
        (roughMagnetic n - samplePhase f n 0) ≤ (1+B)*spacing n^2 := by
    filter_upwards [good,spacing_limit.eventually_lt_const zero_lt_one] with n hn hs
    refine ⟨?_,?_,?_⟩
    · intro j
      unfold rawGauss
      rw [(rough_parts n).1]
      exact unit.exactGauss n j
    · unfold primaryMomentum
      rw [(rough_parts n).2]
      exact primary_initial S.eq (fun j => (S.constraints.actual 0 ⟨le_rfl,S.pos.le⟩ j).2.1) 2 n
    · have err := observed_add (Selector.Spike.seed_close (initialGrid 2 magneticData n) hs.le) hn
      rw [sub_add_sub_cancel] at err
      exact err.trans_eq (by ring)
  obtain ⟨bl,sl,gr⟩ := growth_limit (seed:=roughMagnetic) (by decide : 4 ≤ 4) one_ne_zero
    (by norm_num) m.joined.actual a (1+B) (by positivity) data
  exact ⟨m,bl,sl,gr,rough_selection ht.1 bl⟩

theorem general_growth (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          SelectedLimit κ e μ t (initial d) f seed ∧
          CFLJoint κ e μ t (initial d) f seed ∧ Growth κ e μ t seed := by
  obtain ⟨δ,pδ,start⟩ := short_near s
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  obtain ⟨A,seed,init⟩ := corrected_seed he S
  refine ⟨T,f,A,seed,hT,eq,init,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  have fine : ∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧
      primaryMomentum (seed n) = 0 ∧ observedRms (moves n) (spacing n)
        (seed n - samplePhase f n 0) ≤ Real.sqrt A * spacing n^2 := by
    filter_upwards [init.control S] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.2⟩
  obtain ⟨bl,sl,gr⟩ := growth_limit (seed:=seed) ord hk he W a _ (Real.sqrt_nonneg _) fine
  exact ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,
    sl,bl.cfl he ht.1,gr⟩

#print axioms sharp_magnetic
#print axioms general_growth
end EMKG.Full.Geometry.Charged.Jets.Cauchy
