import PhysicalTangentLinear
import DerivativeTransport

/-! Any common real Fourier multiplier on the retained modes takes a
smooth periodic compatible trial to another compatible trial. No
orthogonality of the state basis or positivity of the weights is required. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open DerivativeProbe

theorem truncate_compatible {α : Type} [Fintype α] (b : Module.Basis α ℝ State)
    (n : ℕ) (w : Freq → ℝ) (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (per : ∀ x y, wrap x = wrap y → u x = u y) (h : Compatible (freeze u)) :
    Compatible (freeze (fun x => ∑ i, truncateReal n w (fun z => b.coord i (u z)) x • b i)) := by
  have ht := (iff_compatible u hu).mp h
  apply (iff_compatible _ (truncateVec_smooth b n w u)).mpr
  exact ⟨fun i => truncateReal_pair_vector b n w hu per grav (gradGrav i) i (ht.gravity i),
    fun i => truncateReal_pair_vector b n w hu per scalar (gradScalar i) i (ht.scalarField i),
    fun i => truncateReal_curl_vector b n w hu per (potential (i+2)) (potential (i+1))
      (mag i) (i+1) (i+2) (ht.curl i)⟩

#print axioms truncate_compatible
end EMKG.Uniform.Torus.Family
