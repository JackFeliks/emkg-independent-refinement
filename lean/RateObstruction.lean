import RateCriterion
import RatePairBound

/-! Failure requires a single fixed test and component that defeats
every nonnegative constant at all sufficiently small positive times. -/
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


def Blowup (f : Fields) (g : ℝ → ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ᶠ t in 𝓝[>] (0:ℝ), C * monitor f t < (t * g t)^2

theorem blowup_iff {g : ℝ → ℝ} : Blowup f g ↔ ¬ Controlled f g := by
  simp only [Blowup,Controlled,not_exists,not_and,not_frequently,not_le]

def Witness (κ e μ : ℝ) (f : Fields) (c : Coeff) : Prop :=
  ∃ s, Test s ∧ (Blowup f (normalGap κ e μ f c (freezeTest s)) ∨
    ∃ i, Blowup f (tangentGap κ e μ f i (freezeTest s)))

theorem witness_iff (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f)
    (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x))
    (A : ∀ x ∈ cube, AnalyticAt ℝ (fieldValue f) (0,x)) (c : Coeff) :
    Witness κ e μ f c ↔ ¬ ∃ τ ∈ Ioc 0 T, ConstraintsOn κ e μ τ f := by
  rw [← weak_iff hk he ht hf hp law G init A c]
  simp only [Witness,WeakEstimate,blowup_iff,not_forall,exists_prop,not_and_or]

def Paired (f : Fields) (g : ℝ → ℝ) : Prop :=
  ∃ (a : Scalar) (b : Axis → Scalar), ContDiff ℝ ∞ a ∧ (∀ i, ContDiff ℝ ∞ (b i)) ∧
    ∃ᶠ t in 𝓝[>] (0:ℝ), t * g t = primaryPair f a b t

theorem Paired.bound {g : ℝ → ℝ} (h : Paired f g) (hf : RegularFields f) : Controlled f g := by
  obtain ⟨a,b,ha,hb,E⟩ := h
  exact controlled_scaled hf ha hb E

theorem Result.from_pairing {b : Fields} (h : Result b f T) (A : SpaceTime → Mat)
    (R : ∀ s, Test s →
      Paired f (normalGap 1 2 1 f (realizedCoefficients 2 1 f A) (freezeTest s)) ∧
        ∀ i, Paired f (tangentGap 1 2 1 f i (freezeTest s))) :
    GravityJets 1 2 1 f ∧ (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ∧
      ∃ τ ∈ Ioc 0 T, ConstraintsOn 1 2 1 τ f ∧ ChargedEndpoint b f τ ∧
        ProjectedLimit 1 2 1 τ b f :=
  (h.criterion (realizedCoefficients 2 1 f A)).mp (fun s S =>
    ⟨(R s S).1.bound h.endpoint.hf,fun i => ((R s S).2 i).bound h.endpoint.hf⟩)

#print axioms witness_iff
#print axioms Result.from_pairing

end ADM

end EMKG.Full.Geometry.Charged.Jets
