import CanonicalTime

/-! Exact evolution law for the projected continuum path. The source here is
evaluated on the full physical slice before projection. Comparing it with
the filtered discrete vector field is a separate consistency estimate. -/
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

theorem projectReal_path_smooth (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun s => projectReal b n p (fun x => u (s,x))) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (projectReal_time b n p u hu t).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (projectReal_time b n p u hu t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun s => projectReal b n p (fun x => u (s,x))) = _
      from funext (fun t => (projectReal_time b n p u hu t).deriv)]
    exact ih (fun z => fderiv ℝ u z timeAxis)
      ((contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const)

theorem canonicalProject_path_smooth (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fun s => canonicalProject b n p (canonicalSlice f s)) := by
  simp_rw [canonicalProject_slice b n p f hf]
  exact projectReal_path_smooth b n p (state f) (state_regular f hf)

theorem canonicalProject_euler_rhs (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (κ e m : ℝ) (f : Fields) (hf : RegularFields f) (t : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ x, (q (f.X (t,x))).PosDef) :
    canonicalProject b n p (fun x => euler (continuumFlux κ e m f) (t,x)) =
      projectReal b n p (fun x => GravityEquation.rhs κ e m (state f) (t,x)) := by
  rw [canonicalProject_euler b n p κ e m f hf]
  exact congrArg (projectReal b n p) (funext fun x => (canonical_rhs κ e m f hf _ hκ (hp x)).symm)

theorem slice_spatialRhs (κ e m : ℝ) (u : SpaceTime → State)
    (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    spatialRhs κ e m (fun x => u (t,x)) = (fun x => GravityEquation.rhs κ e m u (t,x)) := by
  have h : ContDiff ℝ ∞ (fun x : Spatial => u (t,x)) :=
    hu.comp (contDiff_const.prodMk contDiff_id)
  funext x
  have a := congrFun (freeze_rhs κ e m _ h) (t,x)
  have e : spatialD (freeze (fun y => u (t,y))) (t,x) = spatialD u (t,x) :=
    funext (slice_direction u hu t (t,x))
  simpa only [freeze,GravityEquation.rhs,e] using a

theorem canonicalProject_law (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (κ e m τ : ℝ) (f : Fields) (hf : RegularFields f) (law : ContinuumLaw κ e m τ f)
    (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (hκ : κ ≠ 0)
    (hp : ∀ x, (q (f.X (t,x))).PosDef) :
    HasDerivAt (fun s => canonicalProject b n p (canonicalSlice f s))
      (projectReal b n p (spatialRhs κ e m (fun x => state f (t,x)))) t := by
  rw [slice_spatialRhs κ e m (state f) (state_regular f hf),
    ← canonicalProject_euler_rhs b n p κ e m f hf t hκ hp,← funext (law t ht)]
  exact canonicalProject_hasDerivAt b n p f hf t

#print axioms projectReal_path_smooth
#print axioms canonicalProject_path_smooth
#print axioms canonicalProject_euler_rhs
#print axioms slice_spatialRhs
#print axioms canonicalProject_law
end EMKG.Uniform.Torus.Family
