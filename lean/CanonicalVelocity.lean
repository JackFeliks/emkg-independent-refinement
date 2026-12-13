import CanonicalProject

/-! The projection used for the physical state also acts on smooth velocities,
including the off-shell Euler expression. Derivative components of the time
field are identified by the mixed-derivative law of the physical state. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Full.GravityEquation
  Full.PositiveStep Physical
open TimeRef
open scoped ContDiff
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem canonicalProject_spacetime (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u) (cu : Compatible u) (t : ℝ) :
    canonicalProject b n p (fun x => canonical (u (t,x))) =
      projectReal b n p (fun x => u (t,x)) :=
  canonicalProject_state b n p _ (hu.comp (contDiff_const.prodMk contDiff_id))
    (slice_compatible_of_smooth u hu cu t)

theorem canonicalProject_coupled (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : SpaceTime → CanonicalPoint) (hu : ContDiff ℝ ∞ (coupledRate u)) (t : ℝ) :
    canonicalProject b n p (fun x => u (t,x)) =
      projectReal b n p (fun x => coupledRate u (t,x)) := by
  have h := canonicalProject_spacetime b n p (coupledRate u) hu (compatible_state (asFields u)) t
  simp only [canonical_rate] at h
  exact h

theorem canonicalProject_rate (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : SpaceTime → CanonicalPoint) (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    canonicalProject b n p (fun x => u (t,x)) =
      projectReal b n p (fun x => coupledRate u (t,x)) :=
  canonicalProject_coupled b n p u (tangent_rate_smooth u hu) t

theorem canonicalProject_euler (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (κ e m : ℝ) (f : Fields) (hf : RegularFields f) (t : ℝ) :
    canonicalProject b n p (fun x => euler (continuumFlux κ e m f) (t,x)) =
      projectReal b n p (fun x => coupledRate (euler (continuumFlux κ e m f)) (t,x)) :=
  canonicalProject_rate b n p _ (tangent_euler_smooth κ e m f hf) t

theorem canonicalProject_time (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (f : Fields) (hf : RegularFields f) (t : ℝ) :
    canonicalProject b n p (fun x => timeField f (t,x)) =
      projectReal b n p (fun x => fderiv ℝ (state f) (t,x) timeAxis) := by
  have h : ContDiff ℝ ∞ (coupledRate (timeField f)) := by
    rw [← funext (state_time f hf)]
    exact (contDiff_infty_iff_fderiv.mp (state_regular f hf)).2.clm_apply contDiff_const
  simp_rw [state_time f hf]
  exact canonicalProject_coupled b n p (timeField f) h t

#print axioms canonicalProject_rate
#print axioms canonicalProject_euler
#print axioms canonicalProject_time
end EMKG.Uniform.Torus.Family
