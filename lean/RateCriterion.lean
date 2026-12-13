import RateWeak
import RateConverse

/-! A weak estimate with test-dependent sequences of times is an exact
criterion for propagation for a given analytic germ. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy


theorem weak_of_slab (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (ht : 0 < T) (h : ConstraintsOn κ e μ T f) (c : Coeff) : WeakEstimate κ e μ f c := by
  intro s S
  have K {g : ℝ → ℝ} (Z : ∀ t ∈ Icc 0 T, g t = 0) : Controlled f g := by
    refine ⟨0,le_rfl,Eventually.frequently ?_⟩
    filter_upwards [Ioc_mem_nhdsGT ht] with t u
    simp [Z t (Ioc_subset_Icc_self u)]
  exact ⟨K (fun t u => (gap_zero hk hf hp h c (frozen_test S) t u).2.1),
    fun i => K (fun t u => (gap_zero hk hf hp h c (frozen_test S) t u).2.2 i)⟩

theorem weak_iff (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f)
    (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) (c : Coeff) :
    WeakEstimate κ e μ f c ↔ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  constructor
  · intro W
    exact (primary_iff hk he ht hf hp law G A).mp (W.jets hk he ht hf hp law G init).2
  · rintro ⟨τ,u,h⟩
    exact weak_of_slab hk hf hp u.1 h c

theorem Result.criterion {b : Fields} (h : Result b f T) (c : Coeff) :
    WeakEstimate 1 2 1 f c ↔
      GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
        ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
          ProjectedLimit 1 2 1 τ b f := by
  have E := h.endpoint
  constructor
  · intro W
    exact (h.remaining c).mp (W.all one_ne_zero E.hf E.hp 1)
  · rintro ⟨_,_,τ,u,H,_⟩
    exact weak_of_slab one_ne_zero E.hf E.hp u.1 H c

theorem Result.sixth_iff {b : Fields} (h : Result b f T) (c : Coeff) :
    iteratedDeriv 6 (monitor f) 0 = 0 ↔
      ∀ s, Test s → iteratedDeriv 1 (normalGap 1 2 1 f c (freezeTest s)) 0 = 0 ∧
        ∀ i, iteratedDeriv 1 (tangentGap 1 2 1 f i (freezeTest s)) 0 = 0 := by
  have E := h.endpoint
  have F := h.rates.gravitational
  have P := h.rates.primary
  have L := finite_test one_ne_zero (show (2:ℝ) ≠ 0 by norm_num) E.ht E.hf E.hp E.law E.G 3
  have I : iteratedDeriv 6 (monitor f) 0 = 0 ↔ GeometricFlat 1 2 1 f 3 := by
    constructor
    · intro Z
      refine (L.mp ?_).2
      intro i hi
      by_cases u : i=3
      · subst i; exact Z
      · exact h.lower _ (by omega)
    · intro G
      exact L.mpr ⟨fun x => (E.init x).2,G⟩ 3 le_rfl
  rw [I,← coefficient_step (k:=1) one_ne_zero E.hf F P]
  obtain ⟨a,A⟩ := normal_local one_ne_zero 2 1 E.hf E.hp c
  have B := tangent_local 1 2 1 E.hf E.hp
  constructor
  · intro z s S
    constructor
    · rw [A _ (frozen_test S)]
      exact (frozen_localize a 1).mpr (fun x => (z x).1) s S
    · intro i
      rw [(B i).2 _ (frozen_test S)]
      exact (frozen_localize (B i).1 1).mpr (fun x => (z x).2 i) s S
  · intro R x
    constructor
    · apply (frozen_localize a 1).mp _ x
      intro s S
      rw [← A _ (frozen_test S)]
      exact (R s S).1
    · intro i
      apply (frozen_localize (B i).1 1).mp _ x
      intro s S
      rw [← (B i).2 _ (frozen_test S)]
      exact (R s S).2 i

#print axioms weak_iff
#print axioms Result.criterion
#print axioms Result.sixth_iff

end ADM

end EMKG.Full.Geometry.Charged.Jets
