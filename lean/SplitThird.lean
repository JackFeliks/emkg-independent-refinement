import Mathlib

/-! A conditional estimate for the cubic remainder of the midpoint rule.
Only the projected fast direction pays the inverse spatial scale. -/
noncomputable section
namespace EMKG.Full.PositiveStep

set_option synthInstance.maxSize 24576
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Three mixed terms each carry a slow increment. A mesh factor
compensates one fast increment in the purely fast term. -/
theorem split_third (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ) (d f : V) {k L C h : ℝ}
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (bound : ∀ x y z, |B x y z| ≤ C * ‖x‖ * ‖y‖ * ‖z‖)
    (fast : |B f f f| ≤ C * |h| * ‖f‖^3) (proj : ‖f‖ ≤ ‖d‖)
    (slow : ‖d-f‖ ≤ L*k) (scale : |h| * ‖f‖ ≤ L*k) :
    |B d d d| ≤ 4*C*L*k*‖d‖^2 := by
  let M := C * L * k * ‖d‖^2
  have h₁ : |B (d-f) d d| ≤ M := by
    apply (bound (d-f) d d).trans
    calc
      _ ≤ C * (L*k) * ‖d‖ * ‖d‖ := by gcongr
      _ = M := by unfold M; ring
  have h₂ : |B f (d-f) d| ≤ M := by
    apply (bound f (d-f) d).trans
    calc
      _ ≤ C * ‖d‖ * (L*k) * ‖d‖ := by gcongr
      _ = M := by unfold M; ring
  have h₃ : |B f f (d-f)| ≤ M := by
    apply (bound f f (d-f)).trans
    calc
      _ ≤ C * ‖d‖ * ‖d‖ * (L*k) := by gcongr
      _ = M := by unfold M; ring
  have h₄ : |B f f f| ≤ M := by
    apply fast.trans
    calc
      _ = C * (|h| * ‖f‖) * ‖f‖^2 := by ring
      _ ≤ C * (L*k) * ‖d‖^2 := by gcongr
      _ = M := by unfold M; ring
  have split : B d d d = B (d-f) d d + B f (d-f) d + B f f (d-f) + B f f f := by
    simp only [map_sub, sub_apply]
    ring
  rw [split]
  have h₁₂ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have h₁₂₃ := (abs_add_le _ _).trans (add_le_add h₁₂ h₃)
  exact ((abs_add_le _ _).trans (add_le_add h₁₂₃ h₄)).trans_eq (by unfold M; ring)

#print axioms split_third

end EMKG.Full.PositiveStep

