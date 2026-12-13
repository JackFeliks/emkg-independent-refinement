import RegSlope
import WaveRate
import ActualMinimum

/-! Extra spatial information about the same, time-discrete comparison. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

def RegRefRate (U : Region) (κ e μ t B : ℝ) (f : Fields) : Prop :=
  ∃ η δ b ρ L C P : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧ 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ P ∧
  ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
    (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
    ∃ v : ℕ → Phase (Grid n),
    (∀ i ≤ N, BufferAt U (moves n) (spacing n) (v i) ρ) ∧
    (∀ i < N, ∀ j, ‖J (moves n) (spacing n) j (v (i+1)-v i)‖ ≤ k*L) ∧
    (∀ i < N, ∀ j x, ‖J (moves n) (spacing n) (moves n j x) (mid (v (i+1)) (v i)) -
      J (moves n) (spacing n) x (mid (v (i+1)) (v i))‖ ≤ C*spacing n) ∧
    (∀ i ≤ N, ∀ j x, ‖J (moves n) (spacing n) (moves n j x) (v i) - J (moves n) (spacing n) x (v i)‖ ≤ P*spacing n) ∧
    (∀ i ≤ N, ∀ j x, ‖Selector.jetSlope n (v i) j x -
      Selector.jetSlope n (samplePhase f n (i*k)) j x‖ ≤ P*(spacing n ^ 2 + k^2)) ∧
    (∀ x, ‖J (moves n) (spacing n) x (v 0 - samplePhase f n 0)‖ ≤ P*(spacing n)^3) ∧
    (∀ i < N, ∀ j l x, ‖J (moves n) (spacing n) (moves n j x)
      (Selector.translate (axis (n+1) l) (mid (v (i+1)) (v i)) - mid (v (i+1)) (v i)) -
      J (moves n) (spacing n) x
      (Selector.translate (axis (n+1) l) (mid (v (i+1)) (v i)) - mid (v (i+1)) (v i))‖ ≤ P*(spacing n)^2) ∧
    (∀ i < N, ∃ d a : Phase (Grid n), v (i+1) - v i = k • d ∧
      Canonical (H (moves n) (spacing n) κ e μ) omega (mid (v (i+1)) (v i)) a ∧
      (∀ j, ‖J (moves n) (spacing n) j d‖ ≤ L) ∧
      ∀ l x, ‖J (moves n) (spacing n) x
        (Selector.translate (axis (n+1) l) (d-a) - (d-a))‖ ≤ P*(spacing n)^3) ∧
    (∃ x : ℕ → Phase (Grid n), x 0 = x₀ ∧
      (∀ i < N, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) ∧
      (∀ i ≤ N, Inside (moves n) (spacing n) U (x i)) ∧
      ControlOnCells (moves n) (spacing n) k e (b*((spacing n)^2+k^2)) N x (samplePhase f n)) ∧
    ∀ x : ℕ → Phase (Grid n), x 0 = x₀ → ∀ m ≤ N,
      (∀ i < m, Update (moves n) (spacing n) κ e μ k (x i) (x (i+1))) →
      (∀ i ≤ m, Inside (moves n) (spacing n) U (x i)) →
      ∀ i ≤ m, observedRms (moves n) (spacing n) (x i - v i) ≤ b * (spacing n)^2

end EMKG.Full.PositiveStep
