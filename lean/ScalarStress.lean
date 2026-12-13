import ScalarStressLocal
import FluxStress

/-! The canonical constraint sources are exactly the normal projections
of the full spacetime stress at any point satisfying Hamilton's equations. -/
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

open Subsidiary

theorem normal_momentum (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (j : Axis) :
    -lapse f z * totalStress e μ (co f) (potential f) (phiR f) (phiI f) none (some j) z =
      matterMomentum e f j z := by
  simp only [totalStress,Pi.add_apply,mul_add,em_momentum hf A,kg_momentum hf A j]
  rw [← add_div]
  rfl

theorem normal_energy (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) :
    -(totalStress e μ (co f) (potential f) (phiR f) (phiI f) none none z -
      ∑ i, beta f i z * totalStress e μ (co f) (potential f) (phiR f) (phiI f) none (some i) z) =
      normalMatterEnergy e μ f z := by
  have E : normalMatterEnergy e μ f z = emEnergy f z + kgEnergy e μ f z := by
    simp only [normalMatterEnergy,emEnergy,kgEnergy,normalMagnetic,normalGradient,add_div]
    ring
  rw [E,← em_energy hf A,← kg_energy hf A]
  simp only [totalStress,Pi.add_apply,mul_add,sum_add_distrib]
  ring

#print axioms normal_energy
#print axioms normal_momentum
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
