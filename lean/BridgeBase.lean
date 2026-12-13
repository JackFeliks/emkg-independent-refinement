import WaveEndpoint
import GeometricGauss
import EMKGPropagation
/-! Spacetime and charged fields in the canonical temporal gauge, with shift. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Subsidiary ConstraintContact
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

def metric (f : Fields) : EndField := fun z a b =>
  match a,b with
  | none,none => -(lapse f z)^2 +
    ∑ i, ∑ j, q (f.X z) i j * beta f i z * beta f j z
  | none,some j => ∑ i, q (f.X z) i j * beta f i z
  | some i,none => ∑ j, q (f.X z) i j * beta f j z
  | some i,some j => q (f.X z) i j

def co (f : Fields) : EndField := fun z a b =>
  match a,b with
  | none,none => -1 / (lapse f z)^2
  | none,some j => beta f j z / (lapse f z)^2
  | some i,none => beta f i z / (lapse f z)^2
  | some i,some j => inv (f.X z) i j - beta f i z * beta f j z / (lapse f z)^2

def dens (f : Fields) : Scalar := fun z => lapse f z * volume f z
def phiR (f : Fields) : Scalar := fun z => (f.φ z).1
def phiI (f : Fields) : Scalar := fun z => (f.φ z).2
def potential (f : Fields) : OneForm := temporalPotential f.A

theorem dens_pos (hf : RegularFields f) (z : SpaceTime) : 0 < dens f z :=
  mul_pos (hf.lapse z) (Real.sqrt_pos.mpr (hf.det z))
theorem dens_smooth (hf : RegularFields f) : ContDiff ℝ ∞ (dens f) :=
  (lapse_smooth hf).mul (volume_smooth hf)

#print axioms dens_pos
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
