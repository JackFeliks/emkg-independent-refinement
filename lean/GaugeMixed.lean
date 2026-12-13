import GaugePath
import GaugeCovGravity
import GaugeBareMatterLie

/-! The mixed bracket on a Gauss slice. The auxiliary curve need only
share the slice, with prescribed velocity there. -/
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

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


theorem H_lie (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) {i : Axis} (S : Test s)
    {t : ℝ} (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f i s (t,x))
    (G : ∀ x, continuumGauss e f (t,x)=0) (x : Spatial) :
    dt (H κ e μ f) (t,x) = dx (fun z => s z * H κ e μ f z) i (t,x) := by
  let m := fun z => volume f z * normalMatterEnergy e μ f z
  have E : ContDiff ℝ ∞ (normalMatterEnergy e μ f) :=
    contDiff_iff_contDiffAt.mpr fun _ => normalEnergy_reg e μ (by simp) hf
      (field_smooth hf).contDiffAt
  have M : ContDiff ℝ ∞ m := (volume_smooth hf).mul E
  have J : H κ e μ f = fun z => gravityDensity κ f z + m z :=
    funext fun z => (normal_density κ e μ hk hf z).symm
  have A : ContDiff ℝ ∞ (gravityDensity κ f) := by
    have D : gravityDensity κ f = fun z => H κ e μ f z - m z := by
      funext z
      rw [J,add_sub_cancel_right]
    rw [D]
    exact (H_smooth κ e μ hf).sub M
  have U : dt (fun z => gravityDensity κ f z + m z) (t,x) =
      dt (gravityDensity κ f) (t,x) + dt m (t,x) :=
    (line_derivative (A.add M) (t,x) timeAxis).unique
      ((line_derivative A (t,x) timeAxis).fun_add (line_derivative M (t,x) timeAxis))
  have D : dt m (t,x) = dx (fun z => s z * m z) i (t,x) := matter_lie e μ hf S h G x
  rw [J,U,gravity_lie hk e hf S h x,D]
  simp only [mul_add]
  exact (sum_dx (S.left.mul A) (S.left.mul M) i (t,x)).symm

theorem mixed (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    {v : Scalar} (S : Test s) (V : Test v) (p : ∀ z, 0 < s z) (i : Axis)
    (t : ℝ) (G : ∀ x, continuumGauss e f (t,x)=0) :
    symp (pureFlow κ e μ f s) (lieVelocity e f i v) t =
      - spatialIntegral (fun z => dx s i z * (v z * H κ e μ f z)) t := by
  obtain ⟨g,hg,pg,E,W⟩ := realize hf hp (lieVelocity_smooth e hf i V)
    (lieVelocity_periodic e hf hp i V) t
  have h x := (W x).trans (lie_slice e hg hf E i V x).symm
  have G' x := (constraint_slice_transfer κ e μ hg hf E x).2.2.trans (G x)
  rw [symp_trace κ e μ hg hf S p E W, lapse_path hk e μ hg pg S p t]
  have C : spatialIntegral (fun z => s z * dt (H κ e μ g) z) t =
      spatialIntegral (fun z => s z * dx (fun y => v y * H κ e μ g y) i z) t :=
    equal_slice fun x => congrArg (s (t,x) * ·) (H_lie hk e μ hg V h G' x)
  rw [C,dx_integrate S (V.mul (H_test κ e μ hg pg)) i t]
  apply congrArg Neg.neg
  apply equal_slice
  intro x
  rw [H_slice κ e μ hg hf E x]

#print axioms H_lie
#print axioms mixed

end ADM

end EMKG.Full.Geometry.Charged.Jets
