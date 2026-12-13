import SymmetricCauchy
import GridLift

/-! Auxiliary centered spatial regularization for the local Cauchy theorem. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}

def delta (n : ℕ) (i : Axis) (u : Grid n → E) (x : Grid n) : E :=
  (spacing n)⁻¹ • (u (moves n i x) - u x)

def center (n : ℕ) (i : Axis) (u : Grid n → E) (x : Grid n) : E :=
  (2 * spacing n)⁻¹ • (u (moves n i x) - u ((moves n i).symm x))

def jet (n : ℕ) : List Axis → (Grid n → E) → Grid n → E
  | [], u => u
  | i :: w, u => delta n i (jet n w u)

def mean (n : ℕ) (u : Grid n → ℝ) : ℝ :=
  (Fintype.card (Grid n) : ℝ)⁻¹ * ∑ x, u x

def mass (n : ℕ) (u : Grid n → E) : ℝ :=
  mean n (fun x => ‖u x‖ ^ 2)

def rhs (n : ℕ) (A : E → Axis → E → E) (g : E → E) (u : Grid n → E) (x : Grid n) : E :=
  g (u x) + ∑ i, A (u x) i (center n i u x)

def sample (n : ℕ) (d : Spatial → E) (x : Grid n) : E := d (location n x)

def Evolves (n : ℕ) (A : E → Axis → E → E) (g : E → E)
    (u : ℝ → Grid n → E) (t : ℝ) : Prop :=
  HasDerivAt u (rhs n A g (u t)) t

theorem spacing_pos (n : ℕ) : 0 < spacing n := Repair.ProductWords.step_pos _

theorem jet_nil (n : ℕ) (u : Grid n → E) : jet n [] u = u := rfl
theorem jet_cons (n : ℕ) (i : Axis) (w : List Axis) (u : Grid n → E) :
    jet n (i::w) u = delta n i (jet n w u) := rfl

end EMKG.Full.Geometry.Charged.Jets.Torus
