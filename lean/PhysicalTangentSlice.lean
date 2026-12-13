import BandState

/-! Freezing the time coordinate retains every spatial derivative. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem spatialD_freeze {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Spatial → E) (hf : Differentiable ℝ f) (z : SpaceTime) (i : Fin 3) :
    spatialD (fun z : SpaceTime => f z.2) z i = fderiv ℝ f z.2 (Pi.single i 1) := by
  let L : SpaceTime →L[ℝ] Spatial := ContinuousLinearMap.snd ℝ ℝ Spatial
  exact congrArg (fun A : SpaceTime →L[ℝ] E => A (direction i))
    (((hf z.2).hasFDerivAt.comp z L.hasFDerivAt).fderiv)

#print axioms spatialD_freeze
end EMKG.Uniform.Torus.Family
