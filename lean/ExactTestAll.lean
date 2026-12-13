import ExactTestSmear
import ChargedInit

/-! Every primary gauge momentum and every Gauss constraint vanishes.
The shift generators vanish for arbitrary spatial tests and all members
of the family. Initially all scalar smearings vanish as well. -/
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

variable {s : Scalar} {b : Axis → Scalar}

theorem primary_zero (c r : ℝ) (x : Grid n) :
    N ((sample n c r).1.2 x) = 0 ∧ ∀ i, shift ((sample n c r).1.2 x) i = 0 :=
  ⟨(node_primary c r).1,(node_primary c r).2.1⟩

theorem gauss_zero (c r : ℝ) (x : Grid n) :
    rawGauss 1 (sample n c r) x = 0 := by
  rw [rawGauss,sample_density]
  simp [sample,fromSites,node,Repair.Projection.divE,Repair.Projection.charge]

theorem gauss_sum_zero (f : Grid n → ℝ) (c r : ℝ) :
    PreQ.gaussSum (moves n) (spacing n) 1 f (sample n c r) = 0 := by
  apply sum_eq_zero
  exact fun x _ => mul_eq_zero_of_right _ (gauss_zero c r x)

theorem gg_zero (l : Scalar) (n : ℕ) (t c r : ℝ) :
    ggGen 1 l n t (sample n c r) = 0 := gauss_sum_zero _ _ _

theorem cc_zero (B : ∀ i, Test (b i)) (n : ℕ) (t c r : ℝ) :
    ccGen 3 1 (1/2) B n t (sample n c r) = 0 := by
  rw [ccGen,phys_node,phys_node]
  exact sub_self _

theorem dd_zero (B : ∀ i, Test (b i)) (n : ℕ) (t c r : ℝ) :
    ddGen 3 1 (1/2) B n t (sample n c r) = 0 := by
  rw [ddGen,PreQ.shiftD,gauss_sum_zero,cc_zero,sub_zero]

theorem hh_all (S : Test s) (n : ℕ) (t c r : ℝ) :
    hhGen 3 1 (1/2) S n t (sample n c r) =
      ∑ x : Grid n, s (t,location n x) * homogeneousNormalConstraint 3 1 (1/2) (node c r) := by
  rw [hhGen,phys_node,phys_node,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sub_mul]
  change ((s (t,location n x)^2+1+s (t,location n x)) - (s (t,location n x)^2+1)) * _ = _
  rw [add_sub_cancel_left]

theorem hh_start (S : Test s) (n : ℕ) (t : ℝ) {u : ℝ} (hs : u < 1/2) :
    hhGen 3 1 (1/2) S n t (sample n (scale u) (-u)) = 0 := by
  rw [hh_all]
  simp only [(start hs).normal,mul_zero,sum_const_zero]

theorem phys_finish (a : Smear) (n : ℕ) (t : ℝ) {u : ℝ} (hu : 0 < u) (hs : u < 1/2) :
    phys 3 1 (1/2) a n t (sample n (scale u) u) < 0 := by
  rw [phys_node]
  exact sum_neg (fun x _ => mul_neg_of_pos_of_neg (a.pos _) (finish hu hs)) univ_nonempty

#print axioms primary_zero
#print axioms gauss_zero
#print axioms gauss_sum_zero
#print axioms gg_zero
#print axioms cc_zero
#print axioms dd_zero
#print axioms hh_all
#print axioms hh_start
#print axioms phys_finish
end EMKG.Full.Geometry.Charged.ExactTest
