import DirectLimit
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {f : ι → E → F} {g : ι → E → G}

/-- Smooth members, uniform bounds up to order n on each fixed compact set. -/
structure UC (n : ℕ) (f : ι → E → F) : Prop where
  smooth : ∀ a, ContDiff ℝ ∞ (f a)
  bound : ∀ (K : Set E), IsCompact K → ∀ j : ℕ, j ≤ n →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f a) x‖ ≤ B

theorem UC.mono {l : ℕ} (u : UC n f) (h : l ≤ n) : UC l f :=
  ⟨u.smooth,fun K hc j hj => u.bound K hc j (hj.trans h)⟩

#print axioms UC.mono
end EMKG.Full.Length
