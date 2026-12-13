import RateMetric
import RateMomentum
import RateForce
import RateMatterMomentum
/-! Full momentum constraint evolution to first order on a nonuniform
charged trace. The gravitational and matter rates cancel pointwise. -/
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


theorem scalar_rate {u : Scalar} (hu : ContDiff ℝ ∞ u) (x : Spatial) :
    HasDerivAt (fun t => u (t,x)) (dt u (0,x)) 0 :=
  (hu.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _))

variable (d : MagneticData) (ht : 0 ≤ T) (hf : RegularFields f) (hp : PeriodicFields f)
    (eq : SliceEq f (d.fields 1 2 1)) (law : VariationalLaw 1 2 1 T f)
include ht hf hp eq law

theorem momentum_velocity (x : Spatial) :
    dt f.P (0,x) = (flow 1 2 1 (d.fields 1 2 1) (0,x)).1.2 := by
  have E := ((variational_iff 1 2 1 f hf hp T).mp law 0 ⟨le_rfl,ht⟩ x).trans
    (euler_trace 1 2 1 hf (d.regular 1 2 1) eq x)
  exact congrArg (fun u : CanonicalPoint => u.1.2) E

theorem momentum_rate (i : Axis) (x : Spatial) :
    dt (M 1 2 f i) (0,x) = 0 := by
  have P := momentum_velocity d ht hf hp eq law
  have D := gravM_rate d hf eq (stress d) (stress_smooth d) (q_component_velocity d ht hf hp eq law)
    (fun y a b => by rw [P]; exact force d _ a b) i x
  have B := scalar_rate (gravM_smooth hf i) x
  rw [D] at B
  have A := scalar_rate (M_smooth 1 2 hf i) x
  simp only [M_eq_gravM hf i] at A
  rw [M_eq_gravM hf i]
  exact A.unique ((B.fun_add (matter_momentum_rate d ht hf hp eq law x i)).congr_deriv
    (stress_cancel d i x))

#print axioms momentum_rate

end ADM

end EMKG.Full.Geometry.Charged.Jets
