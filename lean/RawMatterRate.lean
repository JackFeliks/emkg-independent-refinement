import RawMatterBase
import HyperChain

/-! Undo the charged-gradient change of variables by differentiating its exact inverse.
Only the matter positions and their derivative variables enter this projection. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {v : SpaceTime → State}

namespace RawM

abbrev Low := Plane × Spatial
abbrev High := (Axis → Plane) × (Axis → Axis → ℝ)
abbrev Data := Low × High

def pick : State →L[ℝ] Data := bounded {
  toFun := fun s => (s.1.2,s.2.2.2.1,s.2.2.2.2.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

def pickJet : OJet →L[ℝ] Data := bounded {
  toFun := fun j => ((j.2.1.1,j.2.2.1.1),j.2.2.2.1.2,j.2.2.2.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

def lowFlux : OJet →L[ℝ] Low := bounded {
  toFun := fun g => (g.2.1.2,g.2.2.1.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl }

def grad : (Axis → Low) →L[ℝ] High := bounded {
  toFun := fun d => (fun i => (d i).1,fun i j => (d i).2 j - (d j).2 i)
  map_add' := by
    intro x y
    refine Prod.ext rfl (funext fun i => funext fun j => ?_)
    exact (sub_add_sub_comm ((x i).2 j) ((x j).2 i) ((y i).2 j) ((y j).2 i)).symm
  map_smul' := by
    intro c x
    refine Prod.ext rfl (funext fun i => funext fun j => ?_)
    exact (mul_sub _ _ _).symm }

def undo (e : ℝ) (s : Data) : Data :=
  (s.1,fun i => s.2.1 i - connection e (0,s.1) i,s.2.2)

def unpack (e : ℝ) := undo e ∘ pick

theorem undo_smooth (e : ℝ) : ContDiff ℝ ∞ (undo e) := by
  unfold undo connection
  fun_prop

theorem unpack_smooth (e : ℝ) : ContDiff ℝ ∞ (unpack e) :=
  (undo_smooth e).comp pick.contDiff

theorem inverse (e : ℝ) : unpack e ∘ observe e = pickJet := by
  funext j
  change ((j.2.1.1,j.2.2.1.1),fun i => j.2.2.2.1.2 i + connection e (low j) i -
    connection e (low j) i,j.2.2.2.2) = _
  simp only [add_sub_cancel_right]
  rfl

theorem unpush (e : ℝ) (s : State) (g : OJet) (F : Axis → OJet) :
    fderiv ℝ (unpack e) s (push e (embed e s.1 s.2) g F) =
      (lowFlux g, grad (fun i => lowFlux (F i))) := by
  let j := embed e s.1 s.2
  have H := ((unpack_smooth e).differentiable (by simp) (observe e j)).hasFDerivAt.comp j
    ((observe_smooth e).differentiable (by simp) j).hasFDerivAt
  have A : observe e j = s := observe_embed _ _ _
  rw [inverse,A] at H
  exact congrArg (fun M : OJet →L[ℝ] Data => M (prolongAssemble (g,F)).2)
    (H.unique pickJet.hasFDerivAt)

theorem pick_rate (κ e μ : ℝ) (s : State) (D : Axis → State) (F : Axis → OJet)
    (H : ∀ i, takeFast (F i) = lowerFlux κ s i + action κ s.1.1 (D i).2) :
    pick (rawRHS κ e μ s D) =
      pick (push e (embed e s.1 s.2) (flux κ e μ s) F) := by
  have E : (fun i => takeFast (F i)) = lowerFlux κ s + fun i => action κ s.1.1 (D i).2 :=
    funext H
  rw [push_split,E,spatial_add,rawRHS,rawSource,rawOperator]
  simp only [map_add,add_assoc]
  apply congrArg (_ + ·)
  change ((0,0), (spatial (lowerFlux κ s)).2.2.1, (spatial (lowerFlux κ s)).2.2.2.2) +
      ((0,0),_,_) = ((0,0),_,_)
  apply Prod.ext
  · exact add_zero _
  · rfl

theorem unpack_rate (κ e μ : ℝ) (s : State) (D : Axis → State) (F : Axis → OJet)
    (H : ∀ i, takeFast (F i) = lowerFlux κ s i + action κ s.1.1 (D i).2) :
    fderiv ℝ (unpack e) s (rawRHS κ e μ s D) =
      (lowFlux (flux κ e μ s), grad (fun i => lowFlux (F i))) := by
  rw [← unpush e s _ F,unpack,fderiv_comp s
    ((undo_smooth e).differentiable (by simp) _) pick.differentiableAt]
  rw [pick.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,pick_rate κ e μ s D F H]

end RawM
#print axioms RawM.unpack_rate
end EMKG.Full.Geometry.Charged.Jets.Hyper
