import StepPairQuadrature
import GaugeAlgebra

/-! The two edge slots are shifted together. Quadrature applies independently
to the site scalar and to each edge scalar. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Geometry.Charged.Jets
open MeasureTheory
namespace PairRule
variable {F : SpaceTime → ℝ} {τ : ℝ}

def pair (a b : CanonicalPoint) := pointOmega a (ADM.physicalPart b)

theorem pair_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → CanonicalPoint} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z => pair (u z) (v z)) := by
  exact ((hu.fst.fst.inner ℝ (ADM.metricPart.contDiff.comp hv.fst.snd)).sub
    (hu.fst.snd.inner ℝ (ADM.metricPart.contDiff.comp hv.fst.fst))).add
      (((ContDiff.sum fun i _ =>
        (contDiff_pi.mp hu.snd.fst.fst i).mul (contDiff_pi.mp hv.snd.snd.fst i)).sub
        (ContDiff.sum fun i _ =>
        (contDiff_pi.mp hu.snd.snd.fst i).mul (contDiff_pi.mp hv.snd.fst.fst i))).add
        (((hu.snd.fst.snd.fst.mul hv.snd.snd.snd.fst).add
          (hu.snd.fst.snd.snd.mul hv.snd.snd.snd.snd)).sub
        ((hu.snd.snd.snd.fst.mul hv.snd.fst.snd.fst).add
          (hu.snd.snd.snd.snd.mul hv.snd.fst.snd.snd))))

def edge (u v : ADM.Velocity) (i : Axis) (z : SpaceTime) :=
  (u z).2.1.1 i * (v z).2.2.1 i - (u z).2.2.1 i * (v z).2.1.1 i

theorem stagger_identity (u v : ADM.Velocity) (h : ℝ) (z : SpaceTime) :
    pair (stagger u h z) (stagger v h z) - pair (u z) (v z) =
    ∑ i, (edge u v i (z + (h/2) • direction i) - edge u v i z) := by
  simp only [pair,pointOmega,ADM.physicalPart,stagger,edge,sum_sub_distrib]
  ring

theorem stagger_rule {u v : ADM.Velocity} (hu : ContDiff ℝ ∞ u) (pu : FieldPeriodic u)
    (hv : ContDiff ℝ ∞ v) (pv : FieldPeriodic v) (τ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 τ →
      |spacing n ^ 3 * (∑ x : Grid n, pair (stagger u (spacing n) (t,location n x))
      (stagger v (spacing n) (t,location n x))) - ADM.symp u v t| ≤ B*spacing n^2 := by
  let F := fun z => pair (u z) (v z)
  have pf : FieldPeriodic F := fun t x y h => congrArg₂ pair (pu t x y h) (pv t x y h)
  obtain ⟨C,c,P⟩ := shifted_rule (pair_smooth hu hv) pf τ
  have he (i : Axis) : ContDiff ℝ ∞ (edge u v i) :=
    ((contDiff_pi.mp hu.snd.fst.fst i).mul (contDiff_pi.mp hv.snd.snd.fst i)).sub
      ((contDiff_pi.mp hu.snd.snd.fst i).mul (contDiff_pi.mp hv.snd.fst.fst i))
  have pe (i : Axis) : FieldPeriodic (edge u v i) := by
    intro t x y h
    simp only [edge,pu t x y h,pv t x y h]
  choose B hB H using fun i => shifted_rule (he i) (pe i) τ
  refine ⟨(∑ i, 2 * B i) + C, add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (by norm_num) (hB i)) c,?_⟩
  intro n t ht
  let r := fun i => (spacing n/2) • direction i
  let D i := nodeSum (edge u v i) n t (r i) - nodeSum (edge u v i) n t 0
  let S := ∑ x : Grid n, pair (stagger u (spacing n) (t,location n x))
      (stagger v (spacing n) (t,location n x))
  have E : S - nodeSum F n t 0 = ∑ i, D i := by
    unfold S F nodeSum
    simp only [add_zero]
    rw [← sum_sub_distrib]
    simp_rw [stagger_identity]
    rw [sum_comm]
    simp only [D,nodeSum,sum_sub_distrib,r,add_zero]
  have A (i : Axis) : |spacing n ^ 3 * D i| ≤ 2 * B i * spacing n ^ 2 := by
    have X := abs_le.mp (H i n t ht (r i) (by simp [r,direction]))
    have Y := abs_le.mp (H i n t ht 0 rfl)
    unfold D
    rw [mul_sub]
    exact abs_le.mpr (by constructor <;> linarith)
  have K : |spacing n ^ 3 * S - spacing n ^ 3 * nodeSum F n t 0| ≤
      (∑ i, 2 * B i) * spacing n ^ 2 := by
    rw [← mul_sub,E,mul_sum,sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => A i)
  have L : |spacing n ^ 3 * nodeSum F n t 0 - ADM.symp u v t| ≤ C * spacing n ^ 2 :=
    P n t ht 0 rfl
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add K L)

#print axioms stagger_rule
end PairRule
end EMKG.Full.Algebra
