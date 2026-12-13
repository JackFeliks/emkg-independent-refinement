import RateForceBase

/-! Smooth diagonal stresses evaluated on the charged initial data. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem stress_smooth (d : MagneticData) (i : Axis) : ContDiff ℝ ∞ (stress d i) := by
  have C : ContDiff ℝ ∞ (fun z : SpaceTime => z.2 0) := by fun_prop
  have B := d.smoothB.comp C
  have L := d.smoothL.comp C
  have D := (contDiff_infty_iff_deriv.mp d.smoothL).2.comp C
  unfold stress
  dsimp only
  split_ifs <;> fun_prop

end EMKG.Full.Geometry.Charged.Jets.ADM
