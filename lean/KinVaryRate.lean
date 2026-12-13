import KinVaryForce

/-! Geometric evolution of the second fundamental form. The Hamiltonian
constraint contributes precisely the pure-trace residual shown below. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

variable {z : SpaceTime} {S : Mat}

theorem normalK_defect (hk : κ ≠ 0) (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (P : primaryZero f z) (M : MomentumRate κ f S z)
    (i j : Axis) :
    normalK κ f i j z = hess f (lapse f) z i j + lapse f z *
      (-spatialRicci (spatialLeviCivita f.X) i j z -
        (shape (f.X z) (admK κ f z)).trace * admK κ f z i j +
        2 * (shape (f.X z) (admK κ f z) * admK κ f z) i j +
        (κ/2) * (S i j + ((normalMatterEnergy e μ f z - ((q (f.X z))⁻¹*S).trace)/2) *
          q (f.X z) i j) + hamC κ e μ f z/4 * q (f.X z) i j) := by
  have C : spatialScalar f.X z - Motion.inertia (q (f.X z)) (admK κ f z) =
      κ * normalMatterEnergy e μ f z + hamC κ e μ f z := by
    simp only [hamC,scalarConstraint,shape,Motion.inertia]
    ring
  have K : admK κ f z = Motion.legendre (κ/volume f z) (q (f.X z)) (q (f.P z)) := rfl
  rw [Motion.normal_principal hf A P,Motion.momentum_force hk hf M,
    Motion.principal_force S (Motion.curvatureMatrix f z) (hess f (lapse f) z) κ
      (lapse f z) (spatialScalar f.X z) (normalMatterEnergy e μ f z) (hamC κ e μ f z)
      (hf.det z) K (Motion.curvature_trace f z) C]
  rfl

theorem normalK_rate (hk : κ ≠ 0) (hf : RegularFields f)
    (A : timeField f z = flow κ e μ f z) (P : primaryZero f z)
    (H : hamC κ e μ f z = 0) (M : MomentumRate κ f S z) (i j : Axis) :
    normalK κ f i j z = hess f (lapse f) z i j + lapse f z *
      (-spatialRicci (spatialLeviCivita f.X) i j z -
        (shape (f.X z) (admK κ f z)).trace * admK κ f z i j +
        2 * (shape (f.X z) (admK κ f z) * admK κ f z) i j +
        (κ/2) * (S i j + ((normalMatterEnergy e μ f z - ((q (f.X z))⁻¹*S).trace)/2) *
          q (f.X z) i j)) := by
  rw [normalK_defect hk hf A P M,H,zero_div,zero_mul,add_zero]

#print axioms normalK_defect
#print axioms normalK_rate
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
