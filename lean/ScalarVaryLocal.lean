import ScalarVaryForm
import FluxVaryBase

/-! No differentiability or periodicity of the trial field W is needed
for the pointwise variation of either matter contribution. -/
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


def stress3 (e μ : ℝ) (f : Fields) (z : SpaceTime) : Mat :=
  Matrix.of fun i j => emSpatial f i j z + kgSpatial e μ f i j z

theorem kg_vary (hf : RegularFields f) {z : SpaceTime} {W : SpaceTime → V} {S : Mat}
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) (e μ : ℝ) :
    HasDerivAt (fun r : ℝ => vol (f.X z + r • W z) * kgEnergy e μ (metricVariation f W r) z)
      (-vol (f.X z) / 2 * ∑ i, ∑ j, kgSpatial e μ f i j z * S i j) 0 :=
  kg_vary_of (hf.det z) (vary_vol (hf.det z) hq) (vary_inv (hf.det z) hq) e μ

theorem kgSpatial_symm (e μ : ℝ) (f : Fields) (i j : Axis) (z : SpaceTime) :
    kgSpatial e μ f i j z = kgSpatial e μ f j i z := by
  have E : q (f.X z) i j = q (f.X z) j i := congrFun (congrFun (q_symmetric _) j) i
  simp only [kgSpatial,E,dot]
  ring

theorem normal_split (e μ : ℝ) (f : Fields) (z : SpaceTime) :
    normalMatterEnergy e μ f z = emEnergy f z + kgEnergy e μ f z := by
  simp only [normalMatterEnergy,emEnergy,kgEnergy,normalMagnetic,normalGradient,add_div]
  ring

#print axioms kg_vary
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
