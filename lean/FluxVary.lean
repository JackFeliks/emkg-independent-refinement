import FluxVaryLocal

/-! The spatial Maxwell stress is the actual metric derivative of
the densitized electromagnetic energy at fixed canonical matter. -/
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

open Maxwell Finset

theorem emSpatial_symm (f : Fields) (i j : Axis) (z : SpaceTime) :
    emSpatial f i j z = emSpatial f j i z := by
  have E (a b) : emSpatial f a b z =
      -normalLowerE f z a * normalLowerE f z b / vol (f.X z)^2 + magBlock f a b z +
      q (f.X z) a b * (electricSq f z / vol (f.X z)^2 - emEnergy f z) := rfl
  rw [E,E,magBlock_symm f i j,show q (f.X z) j i = q (f.X z) i j from
    congrArg (fun M => M i j) (q_symmetric (f.X z))]
  ring

private theorem contract (f : Fields) (S : Mat) (z : SpaceTime) :
    (∑ i, ∑ j, emSpatial f i j z * S i j) =
      -elSlope f S z / vol (f.X z)^2 + magSlope f S z +
      (∑ i, ∑ j, q (f.X z) i j * S i j) *
        (electricSq f z / vol (f.X z)^2 - emEnergy f z) := by
  simp only [elSlope,magSlope,sum_mul,← sum_add_distrib,← sum_neg_distrib,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold emSpatial magBlock electricSq
  ring

private theorem varied_zero (f : Fields) (W : SpaceTime → V) :
    metricVariation f W 0 = f := by simp [metricVariation]

theorem em_vary (hf : RegularFields f) {z : SpaceTime} {W : SpaceTime → V} {S : Mat}
    (hq : q (W z) = q (f.X z) * S * q (f.X z)) :
    HasDerivAt (fun r : ℝ => vol (f.X z + r • W z) * emEnergy (metricVariation f W r) z)
      (-vol (f.X z) / 2 * ∑ i, ∑ j, emSpatial f i j z * S i j) 0 := by
  have V := vary_vol (hf.det z) hq
  have E := electric_slope (W:=W) (z:=z) (f:=f) hq
  have B := magnetic_slope hf hq
  have hv : 0 < vol (f.X z) := Real.sqrt_pos.mpr (hf.det z)
  have D := V.fun_mul ((E.div ((V.pow 2).const_mul 2)
    (by simp only [Pi.pow_apply,zero_smul,add_zero]; positivity)).fun_add (B.div_const 4))
  apply D.congr_deriv
  simp only [Pi.pow_apply,Pi.div_apply,varied_zero,zero_smul,add_zero,contract]
  rw [show emEnergy f z = electricSq f z / (2 * vol (f.X z)^2) + magneticSq f z / 4 from rfl]
  field_simp
  ring

#print axioms em_vary
#print axioms emSpatial_symm
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
