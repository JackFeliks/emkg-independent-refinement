import BridgeBase

/-! The three scalar slots of the local Hamiltonian gradient in temporal
gauge. No restriction is placed on the lapse, shift or spatial gradients. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields}


def kgFlux (e : ℝ) (f : Fields) (i : Axis) (z : SpaceTime) : Plane :=
  lapse f z • normalScalarFlux e f i z + beta f i z • f.p z

def kgSpeed (e : ℝ) (f : Fields) (z : SpaceTime) : Plane :=
  (lapse f z / volume f z) • f.p z + ∑ i, beta f i z • normalGradient e f z i

def kgForce (e μ : ℝ) (f : Fields) (z : SpaceTime) : Plane :=
  (dens f z * μ^2) • f.φ z + ∑ i,
    (e * f.A i z) • ((kgFlux e f i z).2,-(kgFlux e f i z).1)

theorem kgFlux_smooth (e : ℝ) (hf : RegularFields f) (i : Axis) :
    ContDiff ℝ ∞ (kgFlux e f i) :=
  ((lapse_smooth hf).smul (normalScalarFlux_smooth e hf i)).add ((beta_smooth hf i).smul hf.p)

namespace KG
def variation (u w : Plane) (d : Axis → Plane) : OJet := (0,(u,w),0,(0,d),0)

def slope (e μ : ℝ) (f : Fields) (z : SpaceTime) (u w : Plane) (d : Axis → Plane) :=
  dot (kgForce e μ f z) u + dot (kgSpeed e f z) w + ∑ i, dot (kgFlux e f i z) (d i)
end KG
#print axioms kgFlux_smooth
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
