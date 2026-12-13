import EulerWork

/-! A periodic variation testing all canonical residual components at once.
The test is a field variation, so its metric and lapse are unrestricted. -/
noncomputable section
namespace EMKG.Full
open Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

def dualTest (r : SpaceTime → CanonicalPoint) : Fields where
  X z := -(r z).1.2
  P z := (r z).1.1
  A i z := -(r z).2.2.1 i
  φ z := -(r z).2.2.2
  E i z := (r z).2.1.1 i
  p z := (r z).2.1.2

theorem pointOmega_sub_left (a b w : CanonicalPoint) :
    pointOmega (a-b) w = pointOmega a w - pointOmega b w := by
  simp only [pointOmega, dot, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    inner_sub_left, sub_mul, sum_sub_distrib]
  ring

theorem dualTest_periodic {r : SpaceTime → CanonicalPoint} (hp : FieldPeriodic r) :
    PeriodicFields (dualTest r) := by
  refine ⟨?_, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_⟩ <;>
    intro t x y hxy <;> simp only [dualTest, hp t x y hxy]

theorem fieldValue_dual_smooth {r : SpaceTime → CanonicalPoint} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (fieldValue (dualTest r)) :=
  (hr.fst.snd.neg.prodMk hr.fst.fst).prodMk (hr.snd.snd.neg.prodMk hr.snd.fst)

theorem dualTest_sq (r : SpaceTime → CanonicalPoint) (z : SpaceTime) :
    pointOmega (r z) (fieldValue (dualTest r) z) =
      (‖(r z).1.1‖^2 + ‖(r z).1.2‖^2) +
      (((∑ i, ((r z).2.1.1 i)^2) + (∑ i, ((r z).2.2.1 i)^2)) +
        (dot (r z).2.1.2 (r z).2.1.2 + dot (r z).2.2.2 (r z).2.2.2)) := by
  simp only [pointOmega, fieldValue, dualTest, inner_neg_right, real_inner_self_eq_norm_sq,
    dot, Prod.fst_neg, Prod.snd_neg, mul_neg, sum_neg_distrib, sq]
  ring

private theorem plane_nonneg (p : Plane) : 0 ≤ dot p p :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem plane_vanish (p : Plane) (hp : dot p p = 0) : p = 0 := by
  unfold dot at hp
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hp
  exact Prod.ext (mul_self_eq_zero.mp h₁) (mul_self_eq_zero.mp h₂)

private theorem edge_vanish (a : Axis → ℝ) (ha : ∑ i, (a i)^2 = 0) : a = 0 := by
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).mp ha i (mem_univ i)
  exact sq_eq_zero_iff.mp hi

theorem dualTest_nonneg (r : SpaceTime → CanonicalPoint) (z : SpaceTime) :
    0 ≤ pointOmega (r z) (fieldValue (dualTest r) z) := by
  rw [dualTest_sq]
  exact add_nonneg (by positivity)
    (add_nonneg (by positivity) (add_nonneg (plane_nonneg _) (plane_nonneg _)))

theorem dualTest_zero (r : SpaceTime → CanonicalPoint) (z : SpaceTime)
    (he : pointOmega (r z) (fieldValue (dualTest r) z) = 0) : r z = 0 := by
  rw [dualTest_sq] at he
  have hs := add_nonneg (plane_nonneg (r z).2.1.2) (plane_nonneg (r z).2.2.2)
  obtain ⟨hg,hm⟩ := (add_eq_zero_iff_of_nonneg (by positivity)
    (add_nonneg (by positivity) hs)).mp he
  obtain ⟨hX,hP⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hg
  obtain ⟨ha,hp⟩ := (add_eq_zero_iff_of_nonneg (by positivity) hs).mp hm
  obtain ⟨hA,hE⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp ha
  obtain ⟨hφ,hp'⟩ := (add_eq_zero_iff_of_nonneg (plane_nonneg _) (plane_nonneg _)).mp hp
  exact Prod.ext (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hX))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hP))) (Prod.ext
      (Prod.ext (edge_vanish _ hA) (plane_vanish _ hφ))
      (Prod.ext (edge_vanish _ hE) (plane_vanish _ hp')))

#print axioms pointOmega_sub_left
#print axioms dualTest_periodic
#print axioms fieldValue_dual_smooth
#print axioms dualTest_sq
#print axioms dualTest_nonneg
#print axioms dualTest_zero
end EMKG.Full
