import TorusEnergyBase
import TorusJet

/-! A uniform speed bound for the centered scheme on a compact part of
the hyperbolicity domain, using forward gradients only. -/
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

theorem center_bound {M : ℝ} (u : Grid n → E) (D : ∀ i x, ‖delta n i u x‖ ≤ M)
    (i : Axis) (x : Grid n) : ‖center n i u x‖ ≤ M := by
  rw [center_avg,norm_smul,norm_inv,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have L := (norm_add_le (delta n i u x) (delta n i u ((moves n i).symm x))).trans
    (add_le_add (D i _) (D i _))
  linarith

variable [FiniteDimensional ℝ E]

theorem velocity_bound (P : Symmetrized Ω H A g)
    {K : Set E} (hc : IsCompact K) (hi : K ⊆ Ω) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Grid n → E),
      (∀ x, u x ∈ K) → (∀ i x, ‖delta n i u x‖ ≤ M) → ∀ x, ‖rhs n A g u x‖ ≤ C := by
  obtain ⟨G,hG⟩ := hc.exists_bound_of_continuousOn (P.smoothg.continuousOn.mono hi)
  choose B hB using fun i : Axis => hc.exists_bound_of_continuousOn
    ((principalCLM_smooth P i).continuousOn.mono hi)
  refine ⟨1 + |G| + ∑ i, |B i| * M,by positivity,?_⟩
  intro n u hu D x
  unfold rhs
  refine (norm_add_le _ _).trans (add_le_add ((hG _ (hu x)).trans
    ((le_abs_self G).trans (le_add_of_nonneg_left zero_le_one))) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← principalCLM_apply P (hi (hu x)) i]
  exact ((principalCLM P i (u x)).le_opNorm _).trans
    (mul_le_mul ((hB i _ (hu x)).trans (le_abs_self _)) (center_bound u D i x)
      (norm_nonneg _) (abs_nonneg _))

#print axioms velocity_bound
end EMKG.Full.Geometry.Charged.Jets.Torus
