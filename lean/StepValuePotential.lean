import OrbitDataPotential
import StepPair

/-! Uniform value estimate for the subtracted gauge term on an entire
family controlled in the observed root mean square norm. -/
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


theorem potential_value (κ : ℝ) (a : Smear) (hf : RegularFields f) (hp : PeriodicFields f)
    (cl : Close f τ C u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      |spacing n ^ 3 * potential κ a n t (u n t)| ≤ B * spacing n ^ 2 := by
  obtain ⟨S,hS,D,R⟩ := compact_phase hf hp cl
  let g (p : ProfilePoint × Jet) := (p.1,p.2.2.1.1)
  have hc : Continuous g := by unfold g; fun_prop
  have K := ((box_compact τ 1).prod hS).image hc
  obtain ⟨A,B⟩ := K.exists_bound_of_continuousOn (f := potLocal κ a)
    (by
      rintro _ ⟨p,hp,rfl⟩
      exact (potLocal_smooth κ a (g p) (D p.2 hp.2).1).continuousAt.continuousWithinAt)
  refine ⟨(2*π)^3 * |A|,by positivity,?_⟩
  filter_upwards [R,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n L U
  intro t ht
  let d (x : Grid n) := spacing n ^ 2 * potLocal κ a (sampleAt n t x,(u n t).1.1 x)
  have P (x : Grid n) : |d x - 0| ≤ |A| * spacing n ^ 2 := by
    have M := L t ht x
    rw [slots_eq] at M
    unfold d
    rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm,
      ← Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (B _ ?_).trans (le_abs_self _)
    exact ⟨(sampleAt n t x,_),⟨⟨ht,⟨(dh n).le,U.le⟩,location_box n x⟩,M⟩,rfl⟩
  rw [potential_eq]
  simpa only [sum_const_zero,mul_zero,sub_zero] using!
    PairRule.summed_error d (fun _ => 0) |A| P

#print axioms potential_value
end EMKG.Full.Algebra
