import StepValue
import PhysicalJoint

/-! Compactness of the numerical jet region bounds the removed gauge
potential for any phase in that region, independently of the time grid. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open PreQ Metric ConstraintContact

theorem frame_potential (κ : ℝ) (a : Smear) (U : Region) (τ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n),
      Inside (moves n) (spacing n) U y →
      |spacing n ^ 3 * potential κ a n t y| ≤ B * spacing n ^ 2 := by
  let g (p : ProfilePoint × Jet) := (p.1,p.2.2.1.1)
  have hc : Continuous g := by unfold g; fun_prop
  have K := ((box_compact τ 1).prod U.hc).image hc
  obtain ⟨A,B⟩ := K.exists_bound_of_continuousOn (f := potLocal κ a)
    (by
      rintro _ ⟨p,hp,rfl⟩
      exact (potLocal_smooth κ a (g p) (U.hs p.2 hp.2).1).continuousAt.continuousWithinAt)
  refine ⟨(2*π)^3 * |A|,by positivity,?_⟩
  filter_upwards [spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n small
  intro t ht y inside
  let d (x : Grid n) := spacing n ^ 2 * potLocal κ a (sampleAt n t x,y.1.1 x)
  have P (x : Grid n) : |d x - 0| ≤ |A| * spacing n ^ 2 := by
    have M := inside x
    rw [slots_eq] at M
    unfold d
    rw [sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm,
      ← Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (B _ ?_).trans (le_abs_self _)
    exact ⟨(sampleAt n t x,_),⟨⟨ht,⟨(dh n).le,small.le⟩,location_box n x⟩,M⟩,rfl⟩
  rw [potential_eq]
  simpa only [sum_const_zero,mul_zero,sub_zero] using!
    PairRule.summed_error d (fun _ => 0) |A| P

#print axioms frame_potential
end EMKG.Full.Algebra
