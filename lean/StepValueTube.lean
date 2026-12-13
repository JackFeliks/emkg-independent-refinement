import OrbitDataPotential

/-! Compact control of the Hamiltonian values along the mean square tube.
The counting factors cancel under the volume normalization. -/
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


theorem value_uniform (κ e μ : ℝ) (S : Set Jet) (hc : IsCompact S)
    (hi : ∀ j ∈ S, Domain j) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S,
      |Full.density κ e μ x - Full.density κ e μ y| ≤ L*‖x-y‖ := by
  have B : LocallyLipschitzOn S (Full.density κ e μ) := by
    intro x hx
    obtain ⟨k,s,hs,lip⟩ := (smooth_order 1 κ e μ x (hi x hx)).exists_lipschitzOnWith
    exact ⟨k,s,mem_nhdsWithin_of_mem_nhds hs,lip⟩
  obtain ⟨k,lk⟩ := B.exists_lipschitzOnWith_of_compact hc
  exact ⟨k,k.coe_nonneg,fun _ i _ j => by
    rw [← Real.norm_eq_abs]
    exact lk.norm_sub_le i j⟩

theorem grid_value {v w : Phase G} {L : ℝ} (hh : h ≠ 0) (he : e ≠ 0) (hl : 0 ≤ L)
    (lip : ∀ x, |Full.density κ e μ (slots (base h) (J T h) v x) -
        Full.density κ e μ (slots (base h) (J T h) w x)| ≤ L * ‖J T h x (v-w)‖) :
    |Full.H T h κ e μ v - Full.H T h κ e μ w| ≤
      L * (√(Fintype.card G : ℝ) * W T h (v-w)) := by
  rw [H_eq T h κ e μ hh he,energy,energy,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => lip i).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (J_sum _) hl

theorem gen_accuracy (κ μ : ℝ) (he : e ≠ 0) (a : Smear)
    (hf : RegularFields f) (hp : PeriodicFields f) (cl : Close f τ C u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      |spacing n^3 * gen κ e μ a n t (u n t) - spacing n^3 *
        Full.H (moves n) (spacing n) κ e μ (samplePhase (recast a f) n t)| ≤ B * spacing n^2 := by
  obtain ⟨S,hS,D,R⟩ := compact_frame a hf hp cl
  obtain ⟨L,hL,P⟩ := value_uniform κ e μ S hS D
  refine ⟨(2*π)^3 * L * |C|,by positivity,?_⟩
  filter_upwards [R,cl] with n Q M
  intro t ht
  let v := smear a.lapse a.shift n t (u n t)
  let w := samplePhase (recast a f) n t
  let N := (Fintype.card (Grid n) : ℝ)
  have A : |Full.H (moves n) (spacing n) κ e μ v - Full.H (moves n) (spacing n) κ e μ w| ≤
      L * (√N * W (moves n) (spacing n) (v-w)) := by
    apply grid_value (dh n).ne' he hL
    intro x
    have H := P _ (Q t ht x).1 _ (Q t ht x).2
    rw [slots_sub_norm,localError] at H
    exact H
  have E := W_accuracy a t (M t ht)
  have U : 0 < spacing n := dh n
  rw [← mul_sub,abs_mul,abs_of_pos (pow_pos U 3)]
  calc
    _ ≤ spacing n^3 * (L * (√N * (C * spacing n^2 * √N))) :=
      mul_le_mul_of_nonneg_left (A.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left E (by positivity)) hL)) (by positivity)
    _ = N * spacing n^3 * L * C * spacing n^2 := by
      conv => rhs; arg 1; arg 1; arg 1; arg 1; rw [← Real.sq_sqrt (by unfold N; positivity : 0 ≤ N)]
      ring
    _ ≤ _ := by
      rw [show N * spacing n^3 = (2*π)^3 from grid_volume n]
      gcongr
      exact le_abs_self _

#print axioms gen_accuracy
end EMKG.Full.Algebra
