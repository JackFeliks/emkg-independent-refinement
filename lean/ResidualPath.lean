import ResidualProjected
import CanonicalLaw
import DerivativeFlow

/-! The three projected defects compare the actual implicit midpoint
reference stage to the derivative at the physical midpoint. The average
of two endpoints is kept distinct from sampling at the midpoint. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N)
open GravityEquation (rebuild coupledSource)
variable {u v : Spatial → State} {κ e m : ℝ}
open GravityEquation (state)
open PositiveStep

def residualBudget (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n)
    (u : Spatial → State) :=
  ‖projectReal b n (fun d => taper n d * wt s d) (sourceDefect κ e m (poly b s z) u)‖ +
  ‖projectReal b n (fun d => taper n d * wt s d) (symbolDefect κ e m (poly b s z) u)‖ +
  ‖projectReal b n (fun d => taper n d * wt s d) (transportDefect κ e m (poly b s z) u)‖

theorem projectedPath_smooth (b : Module.Basis α ℝ State) (s n : ℕ)
    (f : Fields) (hf : RegularFields f) : ContDiff ℝ ∞ (projectedPath b s n f) :=
  projectReal_path_smooth b n _ (state f) (GravityEquation.state_regular f hf)

theorem projectedPath_rate (b : Module.Basis α ℝ State) (κ e m τ : ℝ) (s n : ℕ)
    (f : Fields) (hf : RegularFields f) (law : ContinuumLaw κ e m τ f)
    (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (hκ : κ ≠ 0)
    (hp : ∀ x, (q (f.X (t,x))).PosDef) :
    deriv (projectedPath b s n f) t =
      projectReal b n (fun d => taper n d * wt s d)
        (spatialRhs κ e m (fun x => state f (t,x))) := by
  have h := canonicalProject_law b n (fun d => taper n d * wt s d) κ e m τ f hf law t ht hκ hp
  simp_rw [canonicalProject_slice b n _ f hf] at h
  exact h.deriv

theorem projectedPath_residual (b : Module.Basis α ℝ State) (κ e m τ : ℝ) (s n : ℕ)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (law : ContinuumLaw κ e m τ f)
    (t k : ℝ) (ht : t+k/2 ∈ Set.Icc 0 τ) (hκ : κ ≠ 0)
    (hp : ∀ x, (q (f.X (t+k/2,x))).PosDef)
    (wp : ∀ x, (q (trial b s
      (avg (projectedPath b s n f t) (projectedPath b s n f (t+k))) x).1.1).PosDef)
    (wn : ∀ x, 0 < N (trial b s
      (avg (projectedPath b s n f t) (projectedPath b s n f (t+k))) x).1.1) :
    ‖flow b κ e m s (avg (projectedPath b s n f t) (projectedPath b s n f (t+k))) -
      deriv (projectedPath b s n f) (t+k/2)‖ ≤
    residualBudget b κ e m s (avg (projectedPath b s n f t) (projectedPath b s n f (t+k)))
      (fun x => state f (t+k/2,x)) := by
  let z := (avg (projectedPath b s n f t) (projectedPath b s n f (t+k)))
  have hz : z ∈ derivativeSpace b n :=
    (derivativeSpace b n).smul_mem (1/2:ℝ)
      ((derivativeSpace b n).add_mem (projected_mem b s n f hf pf t)
        (projected_mem b s n f hf pf (t+k)))
  rw [projectedPath_rate b κ e m τ s n f hf law _ ht hκ hp]
  exact flow_residual_bound b κ e m s z (mem_input s hz).1 wp wn _
    (slice_smooth f hf (t+k/2))
    (fun x => by rw [GravityEquation.rebuild_state]; exact hp x)
    (fun x => by rw [GravityEquation.rebuild_state]; exact hf.lapse _)

#print axioms projectedPath_smooth
#print axioms projectedPath_rate
#print axioms projectedPath_residual
end EMKG.Uniform.Torus.Family
