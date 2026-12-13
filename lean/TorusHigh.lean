import TorusHighBase
import TorusTame

/-! Conditional only on the sampled background remaining in the
compact chart with its low jets bounded. The source and commutator
bounds are derived from smoothness of the original coefficients. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Finset
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}
variable {K : Set E}
variable [FiniteDimensional ℝ E]

theorem total_rate (P : Symmetrized Ω H A g) (hc : IsCompact K) (hi : K ⊆ Ω)
    {m : ℕ} (hm : 8 ≤ m) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : ℝ → Grid n → E) (t : ℝ),
      Evolves n A g u t → (∀ x, u t x ∈ K) →
      (∀ w : List Axis, w.length ≤ m-4 → ∀ x, ‖jet n w (u t) x‖ ≤ M) →
      ∃ d : ℝ, HasDerivAt (fun s => total n H m (u s)) d t ∧ |d| ≤ C * total n H m (u t) :=
  total_rate_of P hc hi hm hM (tame P hc hi hm hM)

#print axioms total_rate
end EMKG.Full.Geometry.Charged.Jets.Torus
