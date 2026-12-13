import ChargedInitialVelocityFlux
import GowdyDifferential

/-! Initial Euler velocities from the full local density. Both derivative
fluxes vanish as fields on the initial slice, so their spatial derivatives
vanish even when the pointwise charge and longitudinal momentum vary. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.SpatialData
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

variable (d : SpatialData) (κ e μ : ℝ)

theorem matter_flux (z : SpaceTime) :
    let b := d.fields κ e μ
    (continuumFlux κ e μ b z).2 = (((μ^2,0),b.p z),(0,fun i => b.E i z),(0,0),0) := by
  let b := d.fields κ e μ
  suffices ((0,(continuumFlux κ e μ b z).2) : OJet) =
      (0,((μ^2,0),b.p z),(0,fun i => b.E i z),(0,0),0) from congrArg Prod.snd this
  apply odot_ext
  intro U
  have H := d.matter_work κ e μ z U
  simp [odot,dot,b] at H ⊢
  exact H

theorem derivative_flux_zero (z : SpaceTime) (i : Axis) :
    (spatialD (continuumFlux κ e μ (d.fields κ e μ)) z i).2.2.2 = 0 := by
  have H := (Gowdy.line_derivative
    (continuumFlux_smooth κ e μ _ (d.regular κ e μ)) z (direction i)).snd.snd.snd
  simp only [d.matter_flux κ e μ] at H
  have H' : HasDerivAt (fun _ : ℝ => ((0,0),0))
      (spatialD (continuumFlux κ e μ (d.fields κ e μ)) z i).2.2.2 0 := H
  exact H'.unique (hasDerivAt_const _ _)

theorem matter_velocity (z : SpaceTime) :
    let b := d.fields κ e μ
    let L := euler (continuumFlux κ e μ b) z
    L.2.1.1=(fun i => b.E i z) ∧ L.2.1.2=b.p z ∧ L.2.2.1=0 ∧ L.2.2.2=(-(μ^2),0) := by
  simp [euler,d.matter_flux κ e μ,d.derivative_flux_zero κ e μ]
  rfl

end EMKG.Full.Geometry.Charged.SpatialData
