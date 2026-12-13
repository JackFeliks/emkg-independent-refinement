import GaugeBareMatterEnergy
import GaugeCovMagnetic

/-! Spatial covariance of the complete matter term on a Gauss slice.
The velocity only needs to agree on that slice. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open ConstraintContact

theorem matter_lie (e μ : ℝ) {f : Fields} (hf : RegularFields f) {i : Axis} {s : Scalar}
    (S : Test s) {t : ℝ} (h : ∀ x : Spatial, timeField f (t,x) = lieVelocity e f i s (t,x))
    (G : ∀ x : Spatial, continuumGauss e f (t,x) = 0) (x : Spatial) :
    dt (fun z => volume f z * normalMatterEnergy e μ f z) (t,x) =
      dx (fun z => s z * (volume f z * normalMatterEnergy e μ f z)) i (t,x) := by
  have E : ContDiff ℝ ∞ (normalMatterEnergy e μ f) :=
    contDiff_iff_contDiffAt.mpr fun _ => normalEnergy_reg e μ (by simp) hf
      (field_smooth hf).contDiffAt
  have D := MatterLie.weight_zero e μ hf S h G x (magnetic_lie e hf S h x)
  rw [product_dx S.left ((volume_smooth hf).mul E)]
  apply sub_eq_iff_eq_add.mp
  change Cov.md i s (fun z => volume f z * normalMatterEnergy e μ f z) (t,x) = _
  rw [Cov.mmul (volume_smooth hf) E,D,Cov.md,volume_lie e hf S h x,
    product_dx S.left (volume_smooth hf)]
  ring

#print axioms matter_lie
end EMKG.Full.Geometry.Charged.Jets.ADM
