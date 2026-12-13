import ExactTestFrame

/-! The sum of the shift transport vanishes by periodicity. The repair
term is exactly the subtracted potential for each spatial test. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.ExactTest
open Physical Set Gowdy Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
open EMKG.Full.Algebra Jets Jets.ADM Jets.ConstraintContact
open Repair.Energy (D)
open Finset Relative
variable {n : ℕ}

theorem sum_transport (a : Comparator.Array n) (c r : ℝ) :
    ∑ x : Grid n, transport (frameX a r x) (frameP c r) (centerV a x) = 0 := by
  have K (x : Grid n) (i j : Axis) : shift (centerV a x i) j = central (fun z => (a z).2 j) x i :=
    congrFun (shift_packInitial _ _ _) j
  simp only [transport,q_center,Matrix.zero_apply,mul_zero,zero_add,K,q_frame a c r]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,sum_central,sum_central]
  ring

theorem sum_repair (a : Comparator.Array n) (c r : ℝ) :
    ∑ x : Grid n, repair 3 (frameX a r x) (roughV a x) =
      ∑ x, Comparator.gaugeTerm 3 (slots (base (spacing n)) (J (moves n) (spacing n))
        (Comparator.setFrame a (sample n c r)) x) := by
  rw [Comparator.potential_grid]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  have K (j : Axis) : shift (roughV a x i) j = rawR (fun z => (a z).2 j) x i :=
    congrFun (shift_packInitial _ _ _) j
  have L0 (j k : Axis) : L (frameX a r x) (roughV a x i) j k = 0 := by
    simp [L,q_rough]
  have E : N (roughV a x i) = rawR (fun z => (a z).1) x i := rfl
  have F : N (frameX a r x) = (a x).1 := rfl
  simp only [L0,zero_mul,sum_const_zero,zero_div,sub_zero,mul_zero,K,E,F,
    inv,vol,q_frame a c r]
  change _ = Real.sqrt (q (node c r).1.1).det * (q (node c r).1.1)⁻¹ i i / (2 * 3) /
    (a x).1 * ((rawR (fun z => (a z).1) x i)^2 -
      ∑ j, ∑ k, q (node c r).1.1 j k * rawR (fun z => (a z).2 j) x i * rawR (fun z => (a z).2 k) x i)
  ring

theorem sum_gravity (a : Comparator.Array n) (c r : ℝ) :
    ∑ x : Grid n, gravity 3 (frameX a r x) (frameP c r)
      (centerV a x) (roughV a x) =
      (∑ x : Grid n, kinetic 3 (frameX a r x) (frameP c r)) +
      ∑ x, Comparator.gaugeTerm 3 (slots (base (spacing n)) (J (moves n) (spacing n))
        (Comparator.setFrame a (sample n c r)) x) := by
  have C (x : Grid n) : curvature 3 (frameX a r x) (centerV a x) = 0 := by
    simp [curvature,gamma,q_center]
  have D (x : Grid n) : driver 3 (frameX a r x) (frameP c r) (centerV a x) = 0 := by
    simp [driver,frameP,(node_primary c r).1,(node_primary c r).2.1]
  simp only [gravity,C,D,add_zero,sum_add_distrib,sum_transport,sum_repair a c r]

#print axioms sum_transport
#print axioms sum_repair
#print axioms sum_gravity
end EMKG.Full.Geometry.Charged.ExactTest
