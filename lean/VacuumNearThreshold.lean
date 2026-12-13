import VacuumNear

/-! A sufficient condition for the near-flat hypotheses that allows
spatially varying configurations and fixes the threshold before the fields. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep EMKG.Uniform.Series EMKG.Uniform.Torus
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem near_threshold (s : ℕ) (center : Physical.V)
    (flat : Physical.q center = 1) (unit : Physical.N center = 1)
    (safe : ∃ ε : ℝ, 0 < ε ∧ ∀ X, ‖X-center‖ ≤ ε →
      (Physical.q X).PosDef ∧ 0 < Physical.N X ∧ Timelike X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ) (f : Fields),
      (∀ t ∈ Icc 0 T, Cap (s+2)
        (Family.gravitySpectrum center (fun x => GravityEquation.state f (t,x))) δ) →
      Nonempty (Family.NearFlat s T f) := by
  obtain ⟨ε,he,good⟩ := safe
  obtain ⟨R,hR,low,high,small⟩ := near_radius s ε he
  refine ⟨R/2, half_pos hR, fun T f size =>
    ⟨⟨center,flat,unit,R/2,R,(half_pos hR).le,half_lt_self hR,low,high,size,
      fun X hx => good X (hx.trans small.le)⟩⟩⟩

#print axioms near_threshold
end EMKG.Full.Length
