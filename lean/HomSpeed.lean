import HomBase

/-! Compact gradient bounds and exact cancellation of all spatial
differences in the adjoint stencil give a uniform speed bound. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Geometry Geometry.Charged Algebra Length Metric
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem hom_bound (U : Region) (κ e μ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (a : CanonicalPoint), Inside T h U (fromSites (fun _ => a)) →
      ∀ i, ‖J T h i (fromSites (fun _ => uniformSpeed h κ e μ a))‖ ≤ L := by
  obtain ⟨B,hB,grad⟩ := compact_siteGrad U κ e μ
  let F : OJet × OJet → Jet := fun p => uniformJet (mid (collapse p.1) (collapse p.2))
  have cc : Continuous collapse := by unfold collapse; fun_prop
  have cj : Continuous uniformJet := by unfold uniformJet fromSites; fun_prop
  have cf : Continuous F := by unfold F mid; fun_prop
  have co := isCompact_closedBall (0 : OJet) B
  obtain ⟨A,est⟩ := (co.prod co).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro G _ T h a ha i
  have each (σ : Bool) : uniformGrad h κ e μ σ a ∈ closedBall (0 : OJet) B := by
    have d := grad T h _ ha σ i
    rw [hom_grad] at d
    rw [mem_closedBall,dist_zero_right]
    exact d
  rw [hom_J]
  exact (est (uniformGrad h κ e μ true a,uniformGrad h κ e μ false a)
    ⟨each true,each false⟩).trans (le_max_left _ _)

theorem hom_jump (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h k : ℝ)
      (x v : Phase G), h ≠ 0 → 0 ≤ k →
      Inside T h U x → Inside T h U v →
      (∀ i j, site x i = site x j) → (∀ i j, site v i = site v j) →
      Update T h κ e μ k x v → jump T h x v ≤ k * L := by
  obtain ⟨L,hL,bd⟩ := hom_bound U κ e μ
  refine ⟨L,hL,?_⟩
  intro G _ T h k x v hh hk hx hv sx sv upd
  obtain ⟨b,eq,can⟩ := upd
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk hL)).mpr
  intro i
  let a := site (mid v x) i
  have m : mid v x = fromSites (fun _ : G => a) := by
    apply (from_site (mid v x)).symm.trans
    apply congrArg fromSites
    funext j
    change mid (site v j) (site x j) = mid (site v i) (site x i)
    rw [sv j i,sx j i]
  have hm := inside_mid _ _ _ x v hx hv
  rw [m] at hm can
  change ‖J T h i (v-x)‖ ≤ _
  rw [eq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk,
    hom_velocity T h κ e μ U a b hh he hm can]
  exact mul_le_mul_of_nonneg_left (bd T h a hm i) hk

#print axioms hom_bound
#print axioms hom_jump
end EMKG.Full.Selector

namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open EMKG.Full.Algebra PositiveStep
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem homogeneous_steps (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (k : ℝ) (x v : Phase (Grid n)), 0 ≤ k →
      Inside (moves n) (spacing n) U x → Inside (moves n) (spacing n) U v →
      (∀ i j, site x i = site x j) → (∀ i j, site v i = site v j) →
      Update (moves n) (spacing n) κ e μ k x v →
      Selector.jump (moves n) (spacing n) x v ≤ k * L ∧
      Selector.StepBounds (moves n) (spacing n) κ L k x v := by
  obtain ⟨L,hL,bd⟩ := Selector.hom_jump U κ e μ he
  refine ⟨L,hL,?_⟩
  intro n k x v hk hx hv sx sv upd
  have b := bd (moves n) (spacing n) k x v (Repair.ProductWords.step_pos _).ne' hk hx hv sx sv upd
  exact ⟨b,constant_step hL sx sv b⟩

#print axioms homogeneous_steps
end EMKG.Full.Geometry.Charged.Jets.Cauchy
