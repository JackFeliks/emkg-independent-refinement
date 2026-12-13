import GowdyBase

/-! Canonical jet and first-variation work for the plane-symmetric scalar field. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Repair.Midpoint Repair.Midpoint.Gauge

def modelJet (κ m R s k a p g : ℝ) : OJet :=
  ((config m R,mom κ m R s,jetX m R k,0),((a,0),(p,0)),(0,0),
    (0,fun i => (if i=0 then g else 0,0)),0)

def noncurvatureWork (κ m R s p g : ℝ) (U : OJet) : ℝ :=
  let X := U.1.1
  let W := U.1.2.1
  let Y := U.1.2.2.1
  2*s*m^2*q W 0 0 + R*(q W 1 1+q W 2 2) + m*R*(1+s)*N W -
    2*s/(κ*m^2)*q X 0 0 + (-(s+1/2)/(κ*R)+R*g^2/2)*(q X 1 1+q X 2 2) -
    2/κ*shift (Y 0) 0 - 2*(s+1/2)/κ*(shift (Y 1) 1+shift (Y 2) 2) +
    p*U.2.1.2.1 + R^2*g*(U.2.2.2.1.2 0).1

/-- Two analytic jet identities realize the algebraic model along a profile. -/
theorem Profile.fieldJet_eq_model {κ : ℝ} (d : Profile κ) (z : SpaceTime)
    (hx : spatialD d.fields.X z = jetX (d.m z) (rad z) (dx d.u z))
    (hf : ∀ i, spatialD d.fields.φ z i = (if i=0 then dx d.φ z else 0,0)) :
    fieldJet d.fields z = modelJet κ (d.m z) (rad z) (dt d.u z) (dx d.u z)
      (d.φ z) (dt d.φ z) (dx d.φ z) := by
  simp only [fieldJet,modelJet,hx,funext hf]
  have zeroB (i j : Axis) : spatialD (d.fields.A j) z i - spatialD (d.fields.A i) z j=0 := by
    simp [Profile.fields,spatialD]
  simp only [zeroB]
  rfl

end EMKG.Full.Geometry.Gowdy
