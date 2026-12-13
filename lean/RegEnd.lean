import RegAccepted
import RegSlopeRate

/-! The exact branch, the uniform step estimate and convergence of
spatial slopes from one physical initialization. Quantifiers expose that
the two cutoffs are independent, including for every accepted prefix. -/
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
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
variable {κ e μ T A F : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}

def CenterLimit (κ e μ T : ℝ) (f : Fields) (seed : Seed) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ Tendsto (jointError T K) Refinement (𝓝 0) ∧
  ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m ≤ N, ∀ x, Accepted κ e μ T n N seed m x →
    ∀ i ≤ m, ∀ a,
      Real.sqrt ((∑ j, ‖centeredSlope n (x i) a j -
        continuumSlope f (i*(T/N)) a (location n j)‖^2) / (Fintype.card (Grid n):ℝ)) ≤
          K * (spacing n^2 + (T/N)^2)

theorem SlopeLimit.centered (r : SlopeLimit κ e μ T f seed) (ht : 0 < T)
    (hf : RegularFields f) (pf : PeriodicFields f) : CenterLimit κ e μ T f seed := by
  obtain ⟨R,P,_,hR,hP,_,_,n₀,N₀,all⟩ := r
  obtain ⟨H,hH,est⟩ := centered_physical_slope T f hf pf
  refine ⟨2*(R+P+H),by positivity,jointError_zero _ _,n₀,max 1 N₀,?_⟩
  intro n hn N hN m hm x ac i hi a
  obtain ⟨pN,dN⟩ := max_le_iff.mp hN
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from pN)
  have kt : 0 < T/N := div_pos ht pos
  have time : (i:ℝ)*(T/N) ∈ Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) kt.le,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.trans hm)) kt.le).trans_eq
      (by field_simp)
  have observed := (all n hn N dN m hm x ac i hi).2.1
  apply (est time observed a).trans
  linarith only [mul_nonneg hR (sq_nonneg (T/N)),mul_nonneg hH (sq_nonneg (T/N))]

structure Independent (κ e μ T : ℝ) (b f : Fields) (seed : Seed) : Prop where
  joint : RegularJoint κ e μ T b f seed
  forward : SlopeLimit κ e μ T f seed
  centered : CenterLimit κ e μ T f seed
  uniform : ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m ≤ N, ∀ x,
    Accepted κ e μ T n N seed m x → ∀ i < m,
      StepBounds (moves n) (spacing n) κ B (T/N) (x i) (x (i+1))
  unique : ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m < N, ∀ x,
    Accepted κ e μ T n N seed m x → ∃! y, Accept κ e μ T n N (x m) y

theorem Corrected.independent {s : ℕ} (init : Corrected e b A seed)
    (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f) :
    Independent κ e μ T b f seed := by
  have joint := (init.regular ord hk he S near).2.2
  have slope := init.slopes ord hk he S near
  exact ⟨joint,slope,slope.centered S.pos S.regular S.periodic,joint.uniform,joint.unique⟩

theorem independent_exact (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields), 0 < T ∧ (∀ j, fieldValue f (0,j) = d j) ∧
        (∃ (A : ℝ) (seed : Seed), Corrected e (initial d) A seed) ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          ∀ (A : ℝ) (seed : Seed), Corrected e (initial d) A seed →
            Independent κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := short_near s
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨R,f,pR,eq,S⟩ := initial_constraints hk he hd hp ha hc
  obtain ⟨T,hT,le,near⟩ := start pR S.regular S.periodic ((config_trace s δ eq).mpr sm)
  refine ⟨T,f,hT,eq,corrected_seed he S,fun t ht => ?_⟩
  obtain ⟨a⟩ := near t ht
  have W := spacetime_restrict S ht.1 (ht.2.trans le)
  exact ⟨join_near he (initial_regular hd ha) (initial_periodic hp) hk W ord a,
    fun _ _ init => init.independent ord hk he W a⟩

#print axioms SlopeLimit.centered
#print axioms Corrected.independent
#print axioms independent_exact
end EMKG.Full.Geometry.Charged.Jets.Cauchy
