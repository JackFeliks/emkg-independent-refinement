import ExactTestGravity

/-! Evaluation of the full physical generator and its scalar, shift
and Gauss components. The spatial tests may vary across the lattice. -/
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
open Finset
variable {n : ℕ}


private theorem matter_node (g : Background (Grid n)) (σ : Bool) (x : Grid n) (c r : ℝ) :
    orientedDensity (moves n) (spacing n) 1 g σ (sample n c r).2 x =
      g.lapse x * ((-r/2)^2/(2*g.volume x) + g.volume x/2*(g.mass^2*(2*c)^2)) := by
  simp [orientedDensity,covariant,edge,Repair.Midpoint.Gauge.magnetic,rawCurl,rotate,
    dot,sample,fromSites,node,← pow_two]

private theorem split_atom (a : Comparator.Array n) (c r : ℝ) (x : Grid n) :
    kinetic 3 (frameX a r x) (frameP c r) + (a x).1 *
      ((-r/2)^2/(2*vol (frameX a r x)) +
        vol (frameX a r x)/2*((1/2:ℝ)^2*(2*c)^2)) =
      (a x).1 * homogeneousNormalConstraint 3 1 (1/2) (node c r) := by
  have E : N (frameX a r x) = (a x).1 := rfl
  simp only [kinetic,E,frameP,tr,mix,vol,q_frame a c r]
  simp [homogeneousNormalConstraint,chargedD,dot,node,tr,mix,vol]
  ring

theorem grid_node (a : Comparator.Array n) (c r : ℝ) :
    Comparator.physical 3 1 (1/2) n a (sample n c r) =
      ∑ x : Grid n, (a x).1 * homogeneousNormalConstraint 3 1 (1/2) (node c r) := by
  rw [Comparator.physical]
  conv =>
    lhs
    lhs
    rw [frozen,Full.H,hamiltonian]
  simp only [matter_node,background,observed]
  change ((∑ x : Grid n, gravity 3 (frameX a r x) (frameP c r) (centerV a x)
    (roughV a x)) + 1 * _) - _ = _
  rw [sum_gravity a c r,one_mul,add_right_comm,add_sub_cancel_right,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← split_atom]
  congr 1
  exact add_self_div_two _

theorem phys_node (a : Smear) (n : ℕ) (t c r : ℝ) :
    phys 3 1 (1/2) a n t (sample n c r) =
      ∑ x : Grid n, a.lapse (t,location n x) * homogeneousNormalConstraint 3 1 (1/2) (node c r) := by
  rw [← Comparator.physical_eq,grid_node]
  rfl

#print axioms grid_node
#print axioms phys_node
end EMKG.Full.Geometry.Charged.ExactTest
