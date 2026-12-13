import TimeJetBase

/-! Linearization of the continuum electromagnetic Gauss density. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Repair.Midpoint

def rate (e : ℝ) (u v : SpaceTime → CanonicalPoint) (z : SpaceTime) : ℝ :=
  (∑ i, spatialD (fun w => (v w).2.2.1 i) z i) +
    e * (charge (v z).2.2.2 (u z).2.1.2 + charge (u z).2.2.2 (v z).2.1.2)

theorem rate_zero_velocity (e : ℝ) (u : SpaceTime → CanonicalPoint) :
    rate e u 0 = 0 := by
  funext z
  simp [rate, spatialD, charge]

end EMKG.Full.Geometry.Charged.Jets
