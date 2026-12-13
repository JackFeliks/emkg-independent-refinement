import TimeCapPath
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open UnitAddTorus

/-- Descend through the continuous surjection from the closed cube.
This avoids any continuity assertion about the chosen representative. -/
theorem descend {g : Spatial → ℝ} (hg : Continuous g)
    (per : ∀ x y, wrap x = wrap y → g x = g y) :
    Continuous (fun p : Point => (g (unwrap p) : ℂ)) := by
  let f : cube → Point := fun x => wrap x.val
  haveI : CompactSpace cube := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous f := by
    unfold f wrap
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp
      (((continuous_apply i).comp continuous_subtype_val).div_const _)
  have onto : Function.Surjective f :=
    fun p => ⟨⟨unwrap p,unwrap_mem p⟩,wrap_unwrap p⟩
  apply (hc.isClosedMap.isQuotientMap hc onto).continuous_iff.mpr
  have eq (x : cube) : g (unwrap (f x)) = g x.val := per _ _ (wrap_unwrap _)
  simp only [Function.comp_def,eq]
  exact Complex.continuous_ofReal.comp (hg.comp continuous_subtype_val)

theorem state_inversion (b : Module.Basis α ℝ State) (u : Spatial → State)
    (hu : Continuous u) (per : ∀ x y, wrap x = wrap y → u x = u y)
    (h : Cap 5 (stateSpectrum b u) A) (i : α) (x : Spatial) :
    HasSum (fun d => phase x d * stateSpectrum b u d i) (↑(b.coord i (u x))) := by
  let g := fun y => b.coord i (u y)
  have hg : Continuous g := (b.coord i).toContinuousLinearMap.continuous.comp hu
  have pg : ∀ y z, wrap y = wrap z → g y = g z :=
    fun y z hz => congrArg (b.coord i) (per y z hz)
  let f : ContinuousMap Point ℂ := ⟨_,descend hg pg⟩
  obtain ⟨B,_,mom⟩ := moment_exists
  have c : Cap 5 (sourceCoeff g) A := component_cap h i
  have sm : Summable (mFourierCoeff f) := by
    apply Summable.of_norm
    change Summable (fun n => ‖sourceCoeff g n‖)
    simpa only [norm_smul,phase,Complex.norm_exp_ofReal_mul_I,one_mul] using
      (c.absolute mom (by decide) 0).1
  have hs := hasSum_mFourier_series_apply_of_summable sm (wrap x)
  have v : f (wrap x) = (b.coord i (u x) : ℂ) :=
    congrArg Complex.ofReal (pg _ _ (wrap_unwrap _))
  rw [v] at hs
  refine hs.congr_fun fun d => ?_
  rw [character,smul_eq_mul,mul_comm]
  rfl

#print axioms descend
#print axioms state_inversion
end Family
end EMKG.Uniform.Torus
