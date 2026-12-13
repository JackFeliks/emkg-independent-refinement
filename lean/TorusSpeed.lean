import TorusBounds
import TorusTame

/-! Estimate all spatial derivatives of the velocity on the same interval
as the state. Each bound uses a finite number of input words. -/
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

theorem UniformJets.through {r : ℝ} {u : Family E} (D : UniformJets r u) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n t, t ∈ Icc (-r) r →
      ∀ w : List Axis, w.length ≤ m → ∀ x, ‖jet n w (u n t) x‖ ≤ B := by
  choose L p h using D
  have K : 0 ≤ ∑ w ∈ words m, L w := Finset.sum_nonneg fun w _ => (p w).le
  refine ⟨1 + ∑ w ∈ words m, L w,add_pos_of_pos_of_nonneg zero_lt_one K,?_⟩
  intro n t ht w hw x
  exact (h w n t ht x).trans ((Finset.single_le_sum (f:=L)
    (fun s _ => (p s).le) (mem_words.mpr hw)).trans (le_add_of_nonneg_left zero_le_one))

variable [FiniteDimensional ℝ E]

theorem speed_jets (P : Symmetrized Ω H A g)
    {K : Set E} (hc : IsCompact K) (hi : K ⊆ Ω) {r : ℝ} {u : Family E}
    (values : ∀ n t, t ∈ Icc (-r) r → ∀ x, u n t x ∈ K) (D : UniformJets r u) :
    UniformJets r (rate A g u) := by
  intro w
  let m := max 8 (w.length + 5)
  obtain ⟨M,hM,L⟩ := D.through (m-4)
  obtain ⟨C,hC,Q⟩ := rhs_tame_low P hc hi (show 8 ≤ m from le_max_left _ _) hM
  refine ⟨C,hC,fun n t h => Q n (u n t) (values n t h) (L n t h) w ?_⟩
  unfold m
  omega

#print axioms speed_jets
end EMKG.Full.Geometry.Charged.Jets.Torus
