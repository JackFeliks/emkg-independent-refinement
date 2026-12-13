import TimeCapBound

/-! Any fixed temporal derivative order admits a band-independent bound.
In particular, the second derivative of the projected velocity is uniformly
bounded on the physical time slab as required by the midpoint secant test. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Full.GravityEquation
  Full.PositiveStep Physical
open TimeRef
open Series
open scoped ContDiff Real
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem projected_iterated_time_bound (b : Module.Basis α ℝ State) (s k : ℕ) (T : ℝ)
    (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      ‖((deriv : (ℝ → SpaceN α n) → ℝ → SpaceN α n)^[k]
        (fun r => projectReal b n (fun d => taper n d * wt s d) (fun x => u (r,x)))) t‖ ≤ A := by
  induction k generalizing u with
  | zero =>
    obtain ⟨A,hA,h⟩ := slab_state_cap b s T u hu pu
    exact ⟨A,hA,fun n t ht => tapered_project_bound b s n _ (h t ht)⟩
  | succ k ih =>
    let v := fun z => fderiv ℝ u z timeAxis
    have hv : ContDiff ℝ ∞ v := (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const
    have pv : FieldPeriodic v := field_derivative_periodic hu pu timeAxis
    obtain ⟨A,hA,h⟩ := ih v hv pv
    refine ⟨A,hA,fun n t ht => ?_⟩
    let p := fun d => taper n d * wt s d
    have eq : deriv (fun r => projectReal b n p (fun x => u (r,x))) =
        (fun r => projectReal b n p (fun x => v (r,x))) :=
      funext fun r => (projectReal_time b n p u hu r).deriv
    rw [Function.iterate_succ_apply,eq]
    exact h n t ht

theorem projectedPath_third_bound (b : Module.Basis α ℝ State) (s : ℕ) (T : ℝ)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      ‖deriv (deriv (deriv (projectedPath b s n f))) t‖ ≤ A :=
  projected_iterated_time_bound b s 3 T (state f) (state_regular f hf) (state_periodic f hf pf)

#print axioms projected_iterated_time_bound
#print axioms projectedPath_third_bound
end EMKG.Uniform.Torus.Family
