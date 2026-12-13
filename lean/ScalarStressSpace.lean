import ScalarStress
import FluxStressSpace

/-! Lower the spacetime stress and restrict both arguments to the
spatial slice. The mixed time component is retained in the contraction. -/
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

theorem stress_spatial (hf : RegularFields f) {z : SpaceTime}
    (A : timeField f z = flow κ e μ f z) (i j : Axis) :
    (∑ a, metric f z (some i) a *
      totalStress e μ (co f) (potential f) (phiR f) (phiI f) a (some j) z) =
      emSpatial f i j z + kgSpatial e μ f i j z := by
  simp only [totalStress,Pi.add_apply,mul_add,sum_add_distrib,em_spatial hf A,kg_spatial hf A]

#print axioms stress_spatial
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
