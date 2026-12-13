import KuhnCube
import CubeTransfer
import Brouwer
import HamiltonianSplit
import LengthLimit

/-! No numerical stability, finite-dimensional existence or consistency
hypothesis. The reference is a prescribed smooth continuum solution. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192



open Family



theorem lattice_fixed_point : ∀ n, BallFP (moves n) (spacing n) :=
  Length.grid_ball (Length.cube_transfer fun _ => fixed_point_unit_cube)

theorem independent_rate (s : ℕ) (U : Region) (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    Rate U κ e μ t B f :=
  near_flat_rate (Module.finBasis ℝ State) s U κ e μ t B hκ he hp ht hB ord
    (Length.hamiltonian_split U κ e μ he) lattice_fixed_point f hf pf ui law a

theorem independent_grid (s : ℕ) (U : Region) (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f) :
    ∃ η δ b : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧
    ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
      (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
      LatticeApproximation U κ e μ f n N k (b*((spacing n)^2+k^2)) x₀ :=
  (independent_rate s U κ e μ t B hκ he hp ht hB ord f hf pf ui law a).lattice

#print axioms lattice_fixed_point
#print axioms independent_rate
#print axioms independent_grid
end EMKG.Full.PositiveStep
