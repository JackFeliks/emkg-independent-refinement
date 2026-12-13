import ExactTestScalar
import StepComparatorApply

/-! The projected geometry in an arbitrary smeared generator. The
metric and its conjugate momentum remain spatially constant. Only
the lapse and shift acquire differences. -/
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

def sample (n : ℕ) (c r : ℝ) : Phase (Grid n) :=
  fromSites (fun _ => node c r)

def frameX (a : Comparator.Array n) (r : ℝ) (x : Grid n) : V :=
  packInitial (diag3 (1+r) (1+r) (1+r),(a x).1,
    (a x).2)

def frameP (c r : ℝ) := (node c r).1.2

def frameG (a : Comparator.Array n) (c r : ℝ) : Grav (Grid n) :=
  (frameX a r,fun _ => frameP c r)

theorem frozen (a : Comparator.Array n) (c r : ℝ) :
    Comparator.setFrame a (sample n c r) =
      (frameG a c r,(sample n c r).2) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext x
    change metricPart (node c r).1.1 + packInitial (0,_,_) = _
    rw [← pack_split]
    simp only [node,q_diag,frameG,frameX]
  · funext x
    change metricPart (node c r).1.2 + (0:V) = frameP c r
    rw [add_zero]
    change packInitial (q (node c r).1.2,0,0) = (node c r).1.2
    simp only [node,q_diag]
    rfl
  · exact add_zero _

theorem q_frame (a : Comparator.Array n) (c r : ℝ) (x : Grid n) :
    q (frameX a r x) = q (node c r).1.1 := by
  simp only [node,q_diag]
  exact q_packInitial _ (Matrix.diagonal_transpose _) _ _

def central (s : Grid n → ℝ) (x : Grid n) (i : Axis) :=
  Repair.Energy.D (moves n i) (2 * spacing n)⁻¹ s x

def rawR (s : Grid n → ℝ) (x : Grid n) (i : Axis) :=
  Repair.Energy.R (moves n i) (2 * spacing n)⁻¹ s x

def centerV (a : Comparator.Array n) (x : Grid n) (i : Axis) : V :=
  packInitial (0,central (fun z => (a z).1) x i,fun k => central (fun z => (a z).2 k) x i)

def roughV (a : Comparator.Array n) (x : Grid n) (i : Axis) : V :=
  packInitial (0,rawR (fun z => (a z).1) x i,fun k => rawR (fun z => (a z).2 k) x i)

theorem observed (a : Comparator.Array n) (c r : ℝ) (x : Grid n) :
    observeG (moves n) (spacing n) x (frameG a c r) =
      (frameX a r x,frameP c r,centerV a x,roughV a x) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext i
    change (2 * spacing n)⁻¹ • (frameX a r (moves n i x) -
      frameX a r ((moves n i).symm x)) = centerV a x i
    rw [frameX,frameX,← map_sub,← map_smul,centerV]
    apply congrArg packInitial
    exact Prod.ext (by simp) rfl
  · funext i
    change (2 * spacing n)⁻¹ • (frameX a r (moves n i x) +
      frameX a r ((moves n i).symm x) - (2:ℝ) • frameX a r x) = roughV a x i
    rw [frameX,frameX,frameX,← map_add,← map_smul,← map_sub,← map_smul,roughV]
    apply congrArg packInitial
    exact Prod.ext (by simp [two_smul ℝ]) rfl

theorem q_center (a : Comparator.Array n) (x : Grid n) (i : Axis) :
    q (centerV a x i) = 0 := q_packInitial (0 : Mat) (by simp) _ _

theorem q_rough (a : Comparator.Array n) (x : Grid n) (i : Axis) :
    q (roughV a x i) = 0 := q_packInitial (0 : Mat) (by simp) _ _

theorem sum_central (s : Grid n → ℝ) (i : Axis) :
    ∑ x : Grid n, central s x i = 0 := by
  simp only [central,Repair.Energy.D,← mul_sum, sum_sub_distrib]
  rw [Equiv.sum_comp (moves n i) s,
    Equiv.sum_comp (moves n i).symm s,sub_self,mul_zero]

#print axioms frozen
#print axioms observed
#print axioms sum_central
end EMKG.Full.Geometry.Charged.ExactTest
