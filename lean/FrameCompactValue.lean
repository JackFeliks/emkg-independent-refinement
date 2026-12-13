import FrameCompact
import StepValueTube
import Reconstruct

/-! Lipschitz transfer of the smeared Hamiltonian in the observed RMS.
No inverse inequality or temporal/spatial coupling is used. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
open PreQ Metric ConstraintContact

theorem frame_value_bound (κ μ : ℝ) {e : ℝ} (he : e ≠ 0) (a : Smear)
    (U : Region) (τ : ℝ) {f : Fields} (hf : RegularFields f) (hp : PeriodicFields f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n),
      Inside (moves n) (spacing n) U y →
      |spacing n^3 * gen κ e μ a n t y - spacing n^3 *
        Full.H (moves n) (spacing n) κ e μ (samplePhase (recast a f) n t)| ≤
        B * PositiveStep.observedRms (moves n) (spacing n) (y - samplePhase f n t) := by
  obtain ⟨S,hS,D,R⟩ := frame_compact a U τ hf hp
  obtain ⟨L,hL,P⟩ := value_uniform κ e μ S hS D
  refine ⟨(2*π)^3 * L,by positivity,?_⟩
  intro n t ht y hy
  let v := smear a.lapse a.shift n t y
  let w := samplePhase (recast a f) n t
  let N := (Fintype.card (Grid n) : ℝ)
  let r := PositiveStep.observedRms (moves n) (spacing n) (y - samplePhase f n t)
  have A : |Full.H (moves n) (spacing n) κ e μ v - Full.H (moves n) (spacing n) κ e μ w| ≤
      L * (√N * W (moves n) (spacing n) (v-w)) := by
    apply grid_value (dh n).ne' he hL
    intro x
    have H := P _ (R n t ht y hy x).1 _ (R n t ht y hy x).2
    rw [slots_sub_norm,localError] at H
    exact H
  have E : W (moves n) (spacing n) (v-w) ≤ r * √N := by
    unfold v w recast
    rw [← smear_sample,smear,freeze_sub]
    apply (proj_W _).trans
    unfold r PositiveStep.observedRms W N
    rw [Real.sqrt_div (obs_nonneg _ _ _),div_mul_cancel₀ _ (by positivity)]
  rw [← mul_sub,abs_mul,abs_of_pos (pow_pos (dh n) 3)]
  calc
    _ ≤ spacing n^3 * (L * (√N * (r * √N))) :=
      mul_le_mul_of_nonneg_left (A.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left E (by positivity)) hL)) (pow_pos (dh n) 3).le
    _ = N * spacing n^3 * L * r := by
      conv => rhs; arg 1; arg 1; arg 1; rw [← Real.sq_sqrt (by unfold N; positivity : 0 ≤ N)]
      ring
    _ = _ := by rw [show N * spacing n^3 = (2*π)^3 from grid_volume n]

#print axioms frame_value_bound
end EMKG.Full.Algebra
