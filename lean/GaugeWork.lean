import GaugeProjection
import GaugeBare

/-! The derivative of a smeared gravitational constraint is a variation
of the full Hamiltonian in a concrete, smooth, periodic direction. -/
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

open MeasureTheory

def work (κ e μ : ℝ) (f u : Fields) : Scalar :=
  fun z => odot (continuumFlux κ e μ f z) (fieldJet u z)

theorem work_integral (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    {u : Fields} (hu : ContDiff ℝ ∞ (fieldValue u)) (pu : PeriodicFields u) (t : ℝ) :
    spatialIntegral (work κ e μ f u) t =
      spatialIntegral (fun z => pointOmega (flow κ e μ f z) (fieldValue u z)) t := by
  have E := continuum_euler_variation κ e μ f hf hp u hu pu t
  simp only [continuumH,spatialIntegral,fieldJet_perturb f u hf hu] at E
  exact (continuum_variation κ e μ f u hf (testJet_continuous u hu) t).unique E

theorem energy_time_omega (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (t : ℝ) : HasDerivAt (continuumH κ e μ f)
      (spatialIntegral (fun z => pointOmega (flow κ e μ f z) (timeField f z)) t) t := by
  apply (continuumH_time κ e μ hf t).congr_deriv
  exact work_integral κ e μ hf hp (u:=unpack (timeField f)) (timeField_smooth f hf)
    (unpack_periodic (timeField_periodic f hf hp)) t

def directionOf (κ e μ : ℝ) (g : Fields) :=
  unpack (fun z => physicalPart (flow κ e μ g z))

theorem direction_smooth (κ e μ : ℝ) (hf : RegularFields f) :
    ContDiff ℝ ∞ (fieldValue (directionOf κ e μ f)) :=
  part_smooth (flow_smooth κ e μ hf)

theorem direction_periodic (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    PeriodicFields (directionOf κ e μ f) := by
  have E := euler_periodic (continuumFlux_smooth κ e μ f hf) (continuumFlux_periodic κ e μ f hf hp)
  exact unpack_periodic (fun t x y h => congrArg physicalPart (E t x y h))

theorem frame_time_work (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (S : Test s) (B : ∀ i, Test (b i)) (p : ∀ z, 0 < s z)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (continuumH κ e μ (frozenFrame f s b))
      (-spatialIntegral (work κ e μ f (directionOf κ e μ (frozenFrame f s b))) t) t := by
  have hr := frozen_regular hf S B p
  have pr := frozen_periodic hp S B
  apply (energy_time_omega κ e μ hr pr t).congr_deriv
  rw [work_integral κ e μ hf hp (direction_smooth κ e μ hr) (direction_periodic κ e μ hr pr)]
  have l := (variational_iff κ e μ f hf hp T).mp law t ht
  unfold spatialIntegral
  rw [← integral_neg]
  apply setIntegral_congr_fun isCompact_Icc.measurableSet
  intro x _
  dsimp only
  rw [frozen_time hf hr]
  rw [l x]
  exact omega_adj _ _

#print axioms frame_time_work

end ADM

end EMKG.Full.Geometry.Charged.Jets
