import WaveDifference
import WaveSource
/-! Pair the full and comparison Hamiltonian velocities with the same generator. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}


namespace DriverWave


def probe (κ e μ : ℝ) (f : Fields) (a : Option Axis) (s : Scalar) :=
  unpack (fun z => physicalPart (generator κ e μ f a s z))

theorem probe_P (κ e μ : ℝ) (f : Fields) (a : Option Axis) (s : Scalar) (z : SpaceTime) :
    Pure ((probe κ e μ f a s).P z) :=
  pure_part (generator κ e μ f a s z).1.2

theorem probe_Y (κ e μ : ℝ) (hf : RegularFields f) (a : Option Axis) (S : Test s)
    (z : SpaceTime) (i : Axis) : Pure (spatialD (probe κ e μ f a s).X z i) := by
  let W := fun z => (generator κ e μ f a s z).1.1
  have U : ContDiff ℝ ∞ W := (generator_smooth κ e μ hf a S).fst.fst
  have E : spatialD (probe κ e μ f a s).X z i = metricPart (spatialD W z i) :=
    (line_derivative (metricPart.contDiff.comp U) z (direction i)).unique
      (metricPart.hasFDerivAt.comp_hasDerivAt (0:ℝ) (line_derivative U z (direction i)))
  rw [E]
  exact pure_part _

def mult (κ e μ : ℝ) (f : Fields) (a b : Option Axis) (s : Scalar) : Scalar :=
  fun z => coeffD κ f b z (jetG (probe κ e μ f a s) z)

theorem symp_diff (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) (S : Test s) (t : ℝ) :
    symp (flow κ e μ f) (generator κ e μ f a s) t -
    symp (flow κ e μ (erase f)) (generator κ e μ f a s) t =
    spatialIntegral (fun z => ∑ b, prim f b z * mult κ e μ f a b s z) t := by
  let u := probe κ e μ f a s
  have hu : ContDiff ℝ ∞ (fieldValue u) := part_smooth (generator_smooth κ e μ hf a S)
  have pu : PeriodicFields u := unpack_periodic
    (fun t x y h => congrArg physicalPart (generator_periodic κ e μ hf hp a S t x y h))
  have A {g : Fields} (hg : RegularFields g) (pg : PeriodicFields g) :
      symp (flow κ e μ g) (generator κ e μ f a s) t = spatialIntegral (work κ e μ g u) t :=
    (work_integral κ e μ hg pg hu pu t).symm
  have B {g : Fields} (hg : RegularFields g) : Continuous (work κ e μ g u) :=
    flux_work_continuous κ e μ hg hu
  rw [A hf hp,A (erase_regular hf) (erase_periodic hp),
    ← spatialIntegral_sub (B hf) (B (erase_regular hf))]
  apply equal_slice
  intro x
  exact work_diff κ e μ hf u (t,x) (probe_P κ e μ f a s (t,x))

#print axioms symp_diff

end DriverWave

end ADM

end EMKG.Full.Geometry.Charged.Jets
