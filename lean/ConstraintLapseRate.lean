import ConstraintLapseFlux
import ConstraintDriverIdeal
import ConstraintShiftFlux
import ConstraintADM

/-! Primary equations derived directly from the unconstrained canonical field.
The remaining input consists solely of the secondary rates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}


namespace LapseFlux
private def pick (i : Axis) : OJet →L[ℝ] ℝ := bounded {
  toFun := fun g => N (g.1.2.2.1 i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
}

theorem slot_deriv (κ e μ : ℝ) (hf : RegularFields f) (i : Axis) (z : SpaceTime) :
    N ((spatialD (continuumFlux κ e μ f) z i).1.2.2.1 i) =
      spatialD (fun p => curveY κ (f.X p) (spatialD f.X p) i) z i +
      dx (driveFlux f i) i z := by
  have H := (pick i).hasFDerivAt.comp_hasDerivAt 0
    (Gowdy.line_derivative (continuumFlux_smooth κ e μ f hf) z (direction i))
  have C : (fun p => curveY κ (f.X p) (spatialD f.X p) i) =
      fun p => (pick i) (continuumFlux κ e μ f p) - driveFlux f i p := by
    funext p
    change _ = N ((continuumFlux κ e μ f p).1.2.2.1 i) - driverY _ _ _
    rw [fluxY κ e μ hf,add_sub_cancel_right]
  have D : ContDiff ℝ ∞ (fun p => curveY κ (f.X p) (spatialD f.X p) i) := by
    rw [C]
    exact ((pick i).contDiff.comp (continuumFlux_smooth κ e μ f hf)).sub (driveFlux_smooth hf i)
  have E : HasDerivAt (fun r : ℝ => N
      ((continuumFlux κ e μ f (z+r • direction i)).1.2.2.1 i))
      (N ((spatialD (continuumFlux κ e μ f) z i).1.2.2.1 i)) 0 := H
  simp_rw [fluxY κ e μ hf] at E
  exact E.unique ((Gowdy.line_derivative D z (direction i)).fun_add
    (Gowdy.line_derivative (driveFlux_smooth hf i) z (direction i)))

end LapseFlux

theorem lapse_identity (hk : κ ≠ 0) (hf : RegularFields f) (e μ : ℝ) (z : SpaceTime) :
    N (flow κ e μ f z).1.2 = -H κ e μ f z + driveCorrection κ f z := by
  change -(N (continuumFlux κ e μ f z).1.1 -
    N (∑ i, (spatialD (continuumFlux κ e μ f) z i).1.2.2.1 i)) = _
  have E (U : Axis → V) : N (∑ i, U i) = ∑ i, N (U i) :=
    map_sum (EuclideanSpace.proj 6 : V →L[ℝ] ℝ) U Finset.univ
  simp only [LapseFlux.fluxX κ e μ hf,E,LapseFlux.slot_deriv κ e μ hf,
    Finset.sum_add_distrib,driveCorrection,driveSource]
  rw [← normal_density κ e μ hk hf z]
  linear_combination -(lapse_curvature κ hf z)

theorem lapse_mod_driver (hk : κ ≠ 0) (hf : RegularFields f) :
    ModDriver κ e μ f (πN f) (fun z => (-1:ℝ)*H κ e μ f z) := by
  refine ⟨driveCorrection κ f,driveCorrection_driver κ hf,?_⟩
  intro t h x
  let L : V →L[ℝ] ℝ := EuclideanSpace.proj 6
  have A := L.hasFDerivAt.comp (t,x) (hf.P.differentiable (by simp) (t,x)).hasFDerivAt
  have B : dt (πN f) (t,x) = N (timeField f (t,x)).1.2 :=
    congrArg (fun F : SpaceTime →L[ℝ] ℝ => F timeAxis) A.fderiv
  rw [B,(h x).1,lapse_identity hk hf e μ]
  simp

structure Secondary (κ e μ : ℝ) (f : Fields) : Prop where
  normal : ModDriver κ e μ f (H κ e μ f) (normalRate κ e μ f)
  tangential : ∀ i, ModDriver κ e μ f (M κ e f i) (tangentRate κ e μ f i)

theorem Secondary.brackets (Q : Secondary κ e μ f) (hk : κ ≠ 0)
    (hf : RegularFields f) : Brackets κ e μ f :=
  ⟨lapse_mod_driver hk hf,shift_mod_driver hk hf,Q.normal,Q.tangential⟩

#print axioms lapse_identity
#print axioms Secondary.brackets

end ADM

end EMKG.Full.Geometry.Charged.Jets
