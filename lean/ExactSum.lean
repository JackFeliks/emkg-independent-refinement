import OrientedVariation
import HomogeneousLaw
import BracketNorm

/-! Summing signed observations erases each finite difference.
No restriction is placed on the phase variation. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.ExactTest
open Physical Set Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]
open Finset Algebra

omit [Fintype G] in
theorem obs_constant (T : Shifts G) (h : ℝ) (σ : Bool) (x : G) (a : CanonicalPoint) :
    oObs T h σ x (fromSites (fun _ => a)) = identify (zeroJet a) := by
  have E : a.1.1 + a.1.1 - (2:ℝ) • a.1.1 = 0 := by module
  change _ = ((a.1.1,a.1.2,0,0),(a.2.1.2,a.2.2.2),
    (a.2.1.1,a.2.2.1),(fun _ => a.2.1.2,0),0)
  cases σ <;> simp [oObs,observeG,fromSites,MatterLift.signed,edge,rawCurl,E,
    show (fun _ : Axis => (0:V)) = 0 from rfl,show (fun _ : Axis => (0:Plane)) = 0 from rfl] <;> rfl

private theorem diff_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Equiv.Perm G) (a : ℝ) (v : G → E) :
    (∑ x, a • (v (p x) - v x)) = 0 := by
  rw [← smul_sum,sum_sub_distrib,Equiv.sum_comp p v,sub_self,smul_zero]

private theorem edge_sum (T : Shifts G) (σ : Bool) (a : Edges G) (i : Axis) :
    (∑ x, edge T σ a i x) = ∑ x, a i x := by
  cases σ
  · exact Equiv.sum_comp (T i).symm (a i)
  · rfl

private theorem curl_sum (T : Shifts G) (h : ℝ) (σ : Bool) (a : Edges G) (i j : Axis) :
    (∑ x, rawCurl T h σ a i j x) = 0 := by
  simp only [rawCurl,sum_sub_distrib,← sum_div,Equiv.sum_comp (turn T σ i) (edge T σ a j),
    Equiv.sum_comp (turn T σ j) (edge T σ a i),sub_self]

theorem obs_sum (T : Shifts G) (h : ℝ) (σ : Bool) (y : Phase G) :
    (∑ x, oObs T h σ x y) = ∑ x, identify (zeroJet (site y x)) := by
  have E (x : G) : identify (zeroJet (site y x)) =
      ((y.1.1 x,y.1.2 x,0,0),(y.2.1.2 x,y.2.2.2 x),
       (fun i => y.2.1.1 i x,fun i => y.2.2.1 i x),(fun _ => y.2.1.2 x,0),0) := rfl
  simp only [E]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_))) <;>
    simp only [Prod.fst_sum,Prod.snd_sum,oObs,observeG,LinearMap.coe_mk,AddHom.coe_mk,
      MatterLift.signed,sum_const_zero]
  · funext i
    rw [Finset.sum_apply,Pi.zero_apply,← smul_sum,sum_sub_distrib,
      Equiv.sum_comp _ y.1.1,Equiv.sum_comp _ y.1.1,sub_self,smul_zero]
  · funext i
    rw [Finset.sum_apply,Pi.zero_apply,← smul_sum,sum_sub_distrib,sum_add_distrib,← smul_sum,
      Equiv.sum_comp _ y.1.1,Equiv.sum_comp _ y.1.1]
    module
  · funext i
    rw [Finset.sum_apply,Finset.sum_apply]
    exact edge_sum _ _ _ _
  · funext i
    rw [Finset.sum_apply,Finset.sum_apply]
    exact edge_sum _ _ _ _
  · funext i
    rw [Finset.sum_apply,Finset.sum_apply]
    exact Equiv.sum_comp _ y.2.1.2
  · funext i
    rw [Finset.sum_apply,Pi.zero_apply]
    exact diff_sum _ _ y.2.1.2
  · funext i j
    rw [Finset.sum_apply,Finset.sum_apply,Pi.zero_apply,Pi.zero_apply]
    exact curl_sum _ _ _ _ _ _

#print axioms obs_constant
#print axioms obs_sum
end EMKG.Full.Geometry.Charged.ExactTest
