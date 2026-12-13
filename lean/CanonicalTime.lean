import CanonicalVelocity

/-! Time differentiation of the physical projected slice. A local bound
on a compact time interval times the representative cube justifies taking
the derivative through every torus integral. Only smooth traces enter. -/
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

open UnitAddTorus

theorem sourceCoeff_time (f : SpaceTime → ℝ) (hf : ContDiff ℝ ∞ f) (n : Freq) (t : ℝ) :
    HasDerivAt (fun s : ℝ => sourceCoeff (fun x => f (s,x)) n)
      (sourceCoeff (fun x => fderiv ℝ f (t,x) timeAxis) n) t := by
  let g (z : SpaceTime) := fderiv ℝ f z timeAxis
  let H (s : ℝ) (x : Point) := mFourier (-n) x * (f (s,unwrap x):ℂ)
  let H' (s : ℝ) (x : Point) := mFourier (-n) x * (g (s,unwrap x):ℂ)
  have hc : Continuous g := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have ih (s : ℝ) : Integrable (H s) μ :=
    source_integrable (f:=fun x => f (s,x)) (hf.continuous.comp
      (continuous_const.prodMk continuous_id)) n
  have ih' : Integrable (H' t) μ :=
    source_integrable (f:=fun x => g (t,x)) (hc.comp
      (continuous_const.prodMk continuous_id)) n
  have comp : IsCompact ((Set.Icc (t-1) (t+1)) ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := comp.exists_bound_of_continuousOn hc.continuousOn
  have bd : ∀ᵐ x ∂μ, ∀ s ∈ Set.Icc (t-1) (t+1), ‖H' s x‖ ≤ B := by
    filter_upwards with x s hs
    dsimp only [H']
    rw [norm_mul,norm_character,one_mul,Complex.norm_real]
    exact hB (s,unwrap x) ⟨hs,unwrap_mem x⟩
  have diff : ∀ᵐ x ∂μ, ∀ s ∈ Set.Icc (t-1) (t+1), HasDerivAt (fun r => H r x) (H' s x) s := by
    filter_upwards with x s _
    have line : HasDerivAt (fun r : ℝ => (r,unwrap x)) timeAxis s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s (unwrap x))
    exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      line).ofReal_comp.const_mul (mFourier (-n) x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=H) (F':=H') (Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith))
    (Filter.Eventually.of_forall fun s => (ih s).aestronglyMeasurable) (ih t)
    ih'.aestronglyMeasurable bd (integrable_const B) diff).2

private theorem toLp_deriv {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {r : ι → E} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => f s i) (r i) t) :
    HasDerivAt (fun s => WithLp.toLp 2 (f s)) (WithLp.toLp 2 r) t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_pi.mpr h)

theorem projectReal_time (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : SpaceTime → State) (hu : ContDiff ℝ ∞ u) (t : ℝ) :
    HasDerivAt (fun s => projectReal b n p (fun x => u (s,x)))
      (projectReal b n p (fun x => fderiv ℝ u (t,x) timeAxis)) t := by
  unfold projectReal
  apply toLp_deriv
  intro k
  apply toLp_deriv
  intro i
  let L := (b.coord i).toContinuousLinearMap
  have d := sourceCoeff_time (fun z => L (u z)) (L.contDiff.comp hu) (mode n k) t
  have e (x : Spatial) : fderiv ℝ (fun z => L (u z)) (t,x) timeAxis =
      L (fderiv ℝ u (t,x) timeAxis) :=
    congrArg (fun A : SpaceTime →L[ℝ] ℝ => A timeAxis)
      (L.hasFDerivAt.comp (t,x) (hu.differentiable (by simp) _).hasFDerivAt).fderiv
  simp_rw [e] at d
  exact d.const_mul (p (mode n k) : ℂ)

theorem canonicalProject_hasDerivAt (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (f : Fields) (hf : RegularFields f) (t : ℝ) :
    HasDerivAt (fun s => canonicalProject b n p (canonicalSlice f s))
      (canonicalProject b n p (fun x => timeField f (t,x))) t := by
  simp_rw [canonicalProject_slice b n p f hf,canonicalProject_time b n p f hf]
  exact projectReal_time b n p (state f) (state_regular f hf) t

#print axioms sourceCoeff_time
#print axioms projectReal_time
#print axioms canonicalProject_hasDerivAt
end EMKG.Uniform.Torus.Family
