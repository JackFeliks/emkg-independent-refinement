import ConstraintPlanarRates
import ConstraintPlanarMatterCalcBase

/-! Plane reduction with a dynamical densitized lapse and longitudinal shift.
The four rates impose no gravitational constraints away from the initial slice.
C and M denote explicit functions of the state and its spatial derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Planar
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace MatterEq
variable {κ e μ T : ℝ} (m : MatterEq e μ T)

def C (κ : ℝ) (z : SpaceTime) :=
  scalarP κ (m.Q z) (m.u z) (m.d z) (dx m.d 0 z) (m.l z) (m.w z) (m.energy z)
def M (κ : ℝ) (z : SpaceTime) :=
  momentumP κ (m.u z) (m.d z) (m.l z) (m.w z) (dx m.w 0 z) (m.momentum z)

theorem sC (κ : ℝ) : ContDiff ℝ ∞ (m.C κ) := by
  have U := m.su
  have V := m.sd
  have B := m.sl
  have A := m.sw
  have D := smooth_dx m.sd 0
  have G := m.sEnergy
  have H := m.sQ
  unfold C scalarP
  fun_prop

theorem sM (κ : ℝ) : ContDiff ℝ ∞ (m.M κ) := by
  have U := m.su
  have V := m.sd
  have B := m.sl
  have A := m.sw
  have D := smooth_dx m.sw 0
  have G := m.sMomentum
  unfold M momentumP
  fun_prop

def dtD (z : SpaceTime) :=
  dRate (m.b z) (dx m.b 0 z) (m.n z) (dx m.n 0 z) (m.d z) (dx m.d 0 z) (m.w z) (dx m.w 0 z)

def dtW (κ : ℝ) (z : SpaceTime) :=
  wRate κ (m.b z) (dx m.b 0 z) (m.n z) (dx m.n 0 z) (m.Q z) (m.d z) (dx m.d 0 z)
    (m.w z) (dx m.w 0 z) (m.longitudinal z) (m.C κ z)

structure Evolution (κ : ℝ) : Prop where
  rateU : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt m.u z = uRate (m.b z) (dx m.b 0 z) (dx (dx m.b 0) 0 z) (m.n z) (dx m.n 0 z)
      (m.u z) (dx m.u 0 z) (m.l z) (dx m.l 0 z)
  rateD : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, dt m.d (t,x) = m.dtD (t,x)
  rateL : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, let z := (t,x)
    dt m.l z = lRate κ (m.b z) (dx m.b 0 z) (m.n z) (dx m.n 0 z) (dx (dx m.n 0) 0 z)
      (m.Q z) (m.u z) (dx m.u 0 z) (m.d z) (dx m.d 0 z) (m.l z) (dx m.l 0 z)
      (m.longitudinal z) (m.transverse z) (m.C κ z)
  rateW : ∀ {t}, t ∈ Ioo 0 T → ∀ x : Spatial, dt m.w (t,x) = m.dtW κ (t,x)


end MatterEq

end EMKG.Full.Geometry.Charged.Jets.Planar
