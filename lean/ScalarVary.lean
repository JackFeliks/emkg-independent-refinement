import ScalarVaryLocal
import FluxVary

/-! Full densitized matter derivative with unrestricted metric direction.
When Hamilton's equations hold at the evaluation point the derivative is
the contraction with the lowered physical spacetime stress. -/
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

theorem stress3_symm (e μ : ℝ) (f : Fields) (z : SpaceTime) :
    (stress3 e μ f z).IsSymm := by
  ext i j
  change emSpatial f j i z + kgSpatial e μ f j i z =
    emSpatial f i j z + kgSpatial e μ f i j z
  rw [emSpatial_symm f j i,kgSpatial_symm e μ f j i]

theorem matter_vary (hf : RegularFields f) {z : SpaceTime} {W : SpaceTime → V} {S : Mat}
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) (e μ : ℝ) :
    HasDerivAt (fun r : ℝ => vol (f.X z + r • W z) *
      normalMatterEnergy e μ (metricVariation f W r) z)
      (-vol (f.X z) / 2 * ∑ i, ∑ j, (emSpatial f i j z + kgSpatial e μ f i j z) * S i j) 0 := by
  have E := (em_vary hf hq).fun_add (kg_vary hf hq e μ)
  simp only [normal_split,mul_add,add_mul,sum_add_distrib]
  exact E

theorem stress_vary (hf : RegularFields f) {z : SpaceTime} {W : SpaceTime → V} {S : Mat}
    (hq : q (W z) = q (f.X z) * S * q (f.X z))
    (A : timeField f z = flow κ e μ f z) :
    HasDerivAt (fun r : ℝ => vol (f.X z + r • W z) *
      normalMatterEnergy e μ (metricVariation f W r) z)
      (-vol (f.X z) / 2 * ∑ i, ∑ j, (∑ a, metric f z (some i) a *
        totalStress e μ (co f) (potential f) (phiR f) (phiI f) a (some j) z) * S i j) 0 := by
  simp only [stress_spatial hf A]
  exact matter_vary hf hq e μ

#print axioms matter_vary
#print axioms stress_vary
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
