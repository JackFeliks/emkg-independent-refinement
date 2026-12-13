import MatterCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A bounded globally Lipschitz extension of the Hamiltonian differential.
The extension is only used to construct trajectories. It agrees with the
physical differential on the whole prescribed region. -/
noncomputable section
namespace EMKG.Full
open scoped NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- Cut off a Lipschitz extension in its finite-dimensional range, outside
a ball containing the values on the original compact set. -/
private theorem bounded_extension {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set X} (hc : IsCompact S) {u : X → E} {L : ℝ≥0}
    (hu : LipschitzOnWith L u S) :
    ∃ (f : X → E) (K B : ℝ≥0), LipschitzWith K f ∧
      (∀ j, ‖f j‖ ≤ (B : ℝ)) ∧ ∀ j ∈ S, f j = u j := by
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨g, hg, he⟩ := hu.extend_finite_dimension
  let φ : ContDiffBump (0 : E) :=
    ⟨max R 1, max R 1 + 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      lt_add_one _⟩
  let cut : E → E := fun y => φ y • y
  have hcut : ContDiff ℝ 1 cut := φ.contDiff.smul contDiff_id
  have hcs : HasCompactSupport cut := φ.hasCompactSupport.smul_right (f' := id)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hcut one_ne_zero
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hcut.continuous
  refine ⟨cut ∘ g, _, B.toNNReal, hK.comp hg, fun j =>
    (hB (g j)).trans (Real.le_coe_toNNReal B), ?_⟩
  intro j hj
  have hm : u j ∈ Metric.closedBall (0 : E) φ.rIn :=
    mem_closedBall_zero_iff.mpr ((hR j hj).trans (le_max_left R 1))
  change φ (g j) • g j = u j
  rw [← he hj, φ.one_of_mem_closedBall hm, one_smul]

theorem extend_gradient (U : Region) (κ e μ : ℝ) :
    ∃ (f : Jet → (Jet →L[ℝ] ℝ)) (K B : ℝ≥0), LipschitzWith K f ∧
      (∀ j, ‖f j‖ ≤ (B : ℝ)) ∧ ∀ j ∈ U.S, f j = Relative.grad (density κ e μ) j := by
  have h : ContDiffOn ℝ 2 (Relative.grad (density κ e μ)) U.S := by
    intro j hj
    have hg : ContDiffAt ℝ 2 (Relative.grad (density κ e μ)) j :=
      (smooth κ e μ j (U.hs _ hj)).fderiv_right (by norm_num)
    exact hg.contDiffWithinAt
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith (by norm_num) U.hv U.hc
  exact bounded_extension U.hc hK

#print axioms extend_gradient
end EMKG.Full
