import RatePower
import RatePeano
import RateVariation

/-! No time derivatives in the hypothesis on the gaps. The test-dependent
times need not coincide, and one inverse power of time may be lost. -/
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


def Controlled (f : Fields) (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ t in 𝓝[>] (0:ℝ), (t * g t)^2 ≤ C * monitor f t

def WeakEstimate (κ e μ : ℝ) (f : Fields) (c : Coeff) : Prop :=
  ∀ s, Test s →
    Controlled f (normalGap κ e μ f c (freezeTest s)) ∧
      ∀ i, Controlled f (tangentGap κ e μ f i (freezeTest s))

theorem Controlled.step {g : ℝ → ℝ} (h : Controlled f g)
    (hf : RegularFields f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (P : PrimaryFlat f (k+2)) :
    iteratedDeriv k g 0 = 0 := by
  obtain ⟨C,c,H⟩ := h
  obtain ⟨K,U⟩ := monitor_order hf P
  apply sequence_zero hg k (C:=C*K)
  exact (H.and_eventually U).mono fun t ht =>
    ht.1.trans ((mul_le_mul_of_nonneg_left ht.2 c).trans_eq (mul_assoc _ _ _).symm)

theorem WeakEstimate.all {c : Coeff} (W : WeakEstimate κ e μ f c)
    (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f) (start : ℕ) :
    SmearedCoefficientTest κ e μ f c start := by
  intro k _ _ P s S
  obtain ⟨N,Mw⟩ := W s S
  obtain ⟨U,E⟩ := normal_local hk e μ hf hp c
  constructor
  · apply N.step hf _ k P
    rw [E _ (frozen_test S)]
    exact gap_smooth S U
  · intro i
    obtain ⟨V,F⟩ := tangent_local κ e μ hf hp i
    apply (Mw i).step hf _ k P
    rw [F _ (frozen_test S)]
    exact gap_smooth S V

theorem WeakEstimate.jets {c : Coeff} (W : WeakEstimate κ e μ f c)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (hf : RegularFields f)
    (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) :
    GravityJets κ e μ f ∧ ∀ n, PrimaryFlat f n :=
  coefficient_jets hk he ht hf hp law G init
    ((smeared_coefficient_iff hk hf hp c).mp (W.all hk hf hp 0))

#print axioms Controlled.step
#print axioms WeakEstimate.jets

end ADM

end EMKG.Full.Geometry.Charged.Jets
