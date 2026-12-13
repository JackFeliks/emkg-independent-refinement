import BracketTube
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}

variable {n : ℕ} {t : ℝ} {a d : Smear}

abbrev samples (f : Fields) (n : ℕ) (t : ℝ) := samplePhase f n t

def Good (e : ℝ) (n : ℕ) (F : Phase (Grid n) → ℝ) (y : Phase (Grid n)) :=
  ContDiffAt ℝ ∞ F y ∧ FirstClass (moves n) (spacing n) e F y

def Fit (κ e μ : ℝ) (f : Fields) (a : Smear) (n : ℕ) (t : ℝ)
    (y : Phase (Grid n)) (A B : ℝ) : Prop :=
  Good e n (gen κ e μ a n t) y ∧
  weak (moves n) (spacing n) (A * spacing n^2 * √(Fintype.card (Grid n) : ℝ))
    (gen κ e μ a n t) y (samples f n t) ∧
  field raiseOmega (gen κ e μ a n t) (samples f n t) = proj (speedSample κ e μ (recast a f) n t) ∧
  W (moves n) (spacing n) (field raiseOmega (gen κ e μ a n t) (samples f n t)) ≤
    B * √(Fintype.card (Grid n) : ℝ)

theorem proj_idem_grid (w : Phase G) : proj (proj w) = proj w := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> funext x <;> exact proj_idem _

end EMKG.Full.Algebra
