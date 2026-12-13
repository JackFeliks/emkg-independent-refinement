import GaugeCovResponse
import GaugeFinishTangent
import GaugeSpatial
import GaugeFinish

/-! No residual, transport, or primary-flatness hypothesis. -/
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


theorem bare_closed (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    BareClosed κ e μ f := by
  intro t G s S
  constructor
  · rw [normalRemainder, generated_as κ e μ hf hp, sub_eq_zero]
    exact normal_closed hk e μ hf hp S t G
  · intro i
    rw [tangentRemainder, shift_as hk e μ hf hp i S t,
      tangent_closed hk e μ hf hp i (frozen_test S) t G,
      tangent_closed hk e μ hf hp i (Linked.const 0) t G,
      lieAction_nil, sub_zero, sub_self]

theorem hamiltonian_bounds
    (hk : κ ≠ 0) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (c : Coeff) {s : Scalar} (S : Test s) :
    GapBound f T (normalGap κ e μ f c (freezeTest s)) ∧
      ∀ i, GapBound f T (tangentGap κ e μ f i (freezeTest s)) :=
  (bare_closed hk e μ hf hp).bounds hk he hf hp law G c S

theorem hamiltonian_weak
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (c : Coeff) : WeakEstimate κ e μ f c :=
  (bare_closed hk e μ hf hp).weak hk he ht hf hp law G c

theorem full_constraint_jets
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) :
    GravityJets κ e μ f ∧ ∀ n, PrimaryFlat f n :=
  (bare_closed hk e μ hf hp).jets hk he ht hf hp law G init

theorem hamiltonian_propagation
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f :=
  (bare_closed hk e μ hf hp).propagate hk he ht hf hp law G init A

#print axioms bare_closed
#print axioms hamiltonian_bounds
#print axioms full_constraint_jets
#print axioms hamiltonian_propagation

end ADM

end EMKG.Full.Geometry.Charged.Jets
