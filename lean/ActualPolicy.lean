import Uncapped

noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Metric
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]

/-- The solver acts on the current state. Its fallback away from the feasible
domain is unconstrained. Each input admitting a physical step must be advanced
to some genuine physical endpoint. -/
def Legal (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (p : ℕ → Phase G → Phase G) : Prop :=
  ∀ (i : ℕ) (x : Phase G), Inside T h U x →
    (∃ y, Inside T h U y ∧ Update T h κ e μ k x y) →
    Inside T h U (p i x) ∧ Update T h κ e μ k x (p i x)

end EMKG.Full.Selector
