import ConstraintPairing

/-! Smeared Hamiltonian input and the complete propagation implication.
The input explicitly isolates the unproved variational identities. -/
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


def shiftAction (κ e μ : ℝ) (f : Fields) (s : Scalar) : Scalar :=
  fun z => ∑ i, dx s i z * (beta f i z * H κ e μ f z)

def lieAction (κ e μ : ℝ) (f : Fields) (i : Axis) (s : Scalar) : Scalar :=
  fun z => s z * dx (lapse f) i z * H κ e μ f z +
    ∑ j, (s z * dx (beta f j) i z * M κ e f j z - beta f j z * dx s j z * M κ e f i z)

/-- The missing bridge from the actual time variation to the canonical
pairings on Gauss-zero slices. Neither constraint propagation nor the
value of any gravitational constraint is a field in this structure. -/
structure Smeared (κ e μ : ℝ) (f : Fields) : Prop where
  normal : ∃ (r : Scalar) (c : Coeff), Driver f r ∧ FieldPeriodic r ∧
    ∀ t, Instant κ e μ f t → ∀ s, Test s →
      spatialIntegral (fun z => s z * (dt (H κ e μ f) z - r z)) t =
        spatialIntegral (normalPair κ e f c s (lapse f)) t -
        spatialIntegral (shiftAction κ e μ f s) t
  tangent : ∀ i, ∃ r : Scalar, Driver f r ∧ FieldPeriodic r ∧
    ∀ t, Instant κ e μ f t → ∀ s, Test s →
      spatialIntegral (fun z => s z * (dt (M κ e f i) z - r z)) t =
        spatialIntegral (lieAction κ e μ f i s) t

theorem normal_action (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (c : Coeff) {s : Scalar} (S : Test s) (t : ℝ) :
    spatialIntegral (normalPair κ e f c s (lapse f)) t -
      spatialIntegral (shiftAction κ e μ f s) t =
    spatialIntegral (weakWork s (normalB κ e f) (normalF κ e μ f)) t := by
  have P := lapse_test hf hp
  have B := H_test κ e μ hf hp
  have A : Test (shiftAction κ e μ f s) :=
    Linked.sum (fun i => (S.spatial i).mul ((beta_test hf hp i).mul B))
  rw [pair_integral hk e hf hp c S P,
    ← spatialIntegral_sub (current_test κ e hf hp S P).left.continuous A.left.continuous]
  apply congrArg (fun u => spatialIntegral u t)
  funext z
  simp only [normalCurrent,normalCovector,shiftAction,weakWork,normalB,normalF,
    dx,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tangent_action (κ e μ : ℝ) (f : Fields) (i : Axis) (s : Scalar) :
    lieAction κ e μ f i s = weakWork s (tangentB κ e μ f i) (tangentF κ e f i) := by
  funext z
  simp only [lieAction,weakWork,tangentB,tangentF,mul_add,Finset.mul_sum,
    Finset.sum_sub_distrib,mul_left_comm,mul_comm]
  ring

theorem Smeared.weak (h : Smeared κ e μ f) (hk : κ ≠ 0) (hf : RegularFields f)
    (hp : PeriodicFields f) : WeakRates κ e μ f := by
  constructor
  · obtain ⟨r,c,R,P,E⟩ := h.normal
    exact ⟨r,R,P,fun t I s S => (E t I s S).trans (normal_action hk e μ hf hp c S t)⟩
  · intro i
    obtain ⟨r,R,P,E⟩ := h.tangent i
    exact ⟨r,R,P,fun t I s S => by rw [E t I s S,tangent_action]⟩

theorem Smeared.complete (h : Smeared κ e μ f) (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) :
    GravityJets κ e μ f ∧ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  have B := ((h.weak hk hf hp).secondary hf hp).brackets hk hf
  exact ⟨(hamiltonian_jets hk he ht hf hp law G init B).1,propagate hk he ht hf hp law G init A B⟩

theorem charged_limit {b : Fields} (h : ChargedEndpoint b f T) (E : Smeared 1 2 1 f) :
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f :=
  h.secondary_suffices ((E.weak one_ne_zero h.hf h.hp).secondary h.hf h.hp)

#print axioms normal_action
#print axioms Smeared.complete
#print axioms charged_limit

end ADM

end EMKG.Full.Geometry.Charged.Jets
