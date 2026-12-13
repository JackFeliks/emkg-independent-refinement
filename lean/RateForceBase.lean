import ConstraintClosure
import ConstraintPrimary

/-! The diagonal force after converting the spatial metric momentum
to a mixed tensor. It is evaluated on the charged flat data. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff

def stress (d : MagneticData) (i : Axis) (z : SpaceTime) :=
  let x := z.2 0
  if i = 0 then -((d.B x)^2+4*(d.L x)^2+1)/2
  else if i = 1 then -(1:ℝ)/2
  else -((deriv d.L x)^2+4*(d.L x)^2+1)/2

def flatMatter (d : MagneticData) (z : SpaceTime) (X : V) :=
  let f := d.fields 1 2 1
  let φ := f.φ z
  let p := f.p z
  let E := fun i => f.E i z
  let B := fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j
  let w := fun i => chargedD 2 (f.A i z) φ (spatialD f.φ z i)
  ((∑ i, ∑ k, q X i k * E i * E k) + dot p p) / (2 * vol X) +
    vol X / 4 * (∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l) +
    vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + (1:ℝ)^2 * dot φ φ)

theorem stress_second (d : MagneticData) (z : SpaceTime) :
    stress d 1 z = -(1:ℝ)/2 := by simp [stress]

end EMKG.Full.Geometry.Charged.Jets.ADM
