import ZeroLength
import SignedCanonical

/-! The two signed Hamiltonian velocities in common site labels. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576

def speedSample (κ e μ : ℝ) (f : Fields) (n : ℕ) (t : ℝ) :=
  fromSites (fun x => signedMean (spacing n) (hamiltonianVelocity κ e μ f) (sampleAt n t x))

theorem speedSample_eq (κ e μ : ℝ) (f : Fields) (n : ℕ) (t : ℝ) :
    speedSample κ e μ f n t =
      fromSites (fun x => signedMean (spacing n) (hamiltonianVelocity κ e μ f) (sampleAt n t x)) := rfl
end EMKG.Full.Algebra
