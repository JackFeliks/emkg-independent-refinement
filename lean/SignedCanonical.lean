import SignedEndpoint
import SignedScatter
import FieldSampling
import OrientedVariation
import Symplectic
import PhysicalFlux

/-! The two signed profile samples give the canonical velocity of the
actual finite Hamiltonian on every positive grid, at any time. -/
noncomputable section
namespace EMKG.Full
open Repair.Midpoint.Gauge Relative
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 160000

private theorem mean_pair {G : Type} [Fintype G] (a b : G → CanonicalPoint) (w : Phase G) :
    omega (fromSites (fun x => (2 : ℝ)⁻¹ • (a x + b x))) w =
      (omega (fromSites a) w + omega (fromSites b) w) / 2 := by
  change omega ((2 : ℝ)⁻¹ • (fromSites a + fromSites b)) w = _
  rw [omega_smul_left,omega_add_left]
  ring

variable (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
include hf hp

theorem signed_work (n : ℕ) (t : ℝ) (σ : Bool) (w : Phase (Grid n)) :
    orientedWork (moves n) (spacing n) κ e μ σ (samplePhase f n t) w =
      omega (fromSites (fun x => hamiltonianVelocity κ e μ f
        (step (spacing n) σ,sampleAt n t x))) w := by
  have ep := signed_endpoint (physicalFlux_smooth κ e μ f hf)
    (physicalFlux_periodic κ e μ f hf hp) n t σ
  simp only [hamiltonianVelocity,ep]
  rw [← scatter_pair]
  unfold orientedWork
  apply Finset.sum_congr rfl
  intro x _
  rw [oProfile_sample f hf hp]
  rfl

theorem signed_canonical (he : e ≠ 0) (n : ℕ) (t : ℝ) :
    Canonical (H (moves n) (spacing n) κ e μ) omega (samplePhase f n t)
      (fromSites (fun x => signedMean (spacing n) (hamiltonianVelocity κ e μ f)
        (sampleAt n t x))) := by
  intro w
  have D := oriented_variation (moves n) (spacing n) κ e μ
    (Repair.ProductWords.step_pos _).ne' he (samplePhase f n t) w
    (fun x => hf.det (t,location n x)) (fun x => hf.lapse (t,location n x))
  rw [signed_work κ e μ f hf hp n t true w,signed_work κ e μ f hf hp n t false w] at D
  unfold signedMean
  rw [mean_pair (fun x => hamiltonianVelocity κ e μ f (spacing n,sampleAt n t x))
    (fun x => hamiltonianVelocity κ e μ f (-spacing n,sampleAt n t x))]
  exact D

#print axioms signed_work
#print axioms signed_canonical
end EMKG.Full
