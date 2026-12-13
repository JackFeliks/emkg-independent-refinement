import FamilyMatter
import FamilyMetric
import FamilyGravity

/-! Spectral size and difference control of the full gauge-fixed
continuum density for a family of nonlinear EMKG jets. -/
noncomputable section
namespace EMKG.Uniform.Series
open Full Physical
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {C r D : ℝ} {j : ι → Spatial → OJet}

structure JetFamily (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet) : Prop where
  config : ∀ a, Controlled s δ (fun t x => (j t x).1.1 a)
  momentum : ∀ a, Controlled s δ (fun t x => (j t x).1.2.1 a)
  gradient : ∀ i a, Controlled s δ (fun t x => (j t x).1.2.2.1 i a)
  matter : MatterFamily s δ j

def MetricFamily (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet) : Prop :=
  (∀ i k, Controlled s δ (fun t x => inv (j t x).1.1 i k)) ∧
  Controlled s δ (fun t x => vol (j t x).1.1) ∧
  Controlled s δ (fun t x => (vol (j t x).1.1)⁻¹)

theorem density_control (κ e μ : ℝ) (hs : 4 ≤ s) (a : JetFamily s δ j)
    (b : MetricFamily s δ j) :
    Controlled s δ (fun t x => continuumDensity κ e μ (j t x)) := by
  let X := fun t x => (j t x).1.1
  let P := fun t x => (j t x).1.2.1
  let Y := fun t x => (j t x).1.2.2.1
  have g := gravity_control (X:=X) (P:=P) (Y:=Y) κ hs a.config a.momentum a.gradient
    b.1 b.2.1 b.2.2
  have q := q_control (X:=X) a.config hs
  have n := N_control (X:=X) a.config
  have w := shift_control (X:=X) a.config
  have f := matter_control e μ hs a.matter q n w b.1 b.2.1 b.2.2
  exact g.add f hs

theorem metric_from_slots {z : ι → Freq → Raw} (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s)
    (hr : 0 ≤ r) (hd : 0 ≤ D) (ex : ∀ t, RawRep (fun x => (j t x).1.1) (z t))
    (h : ∀ t, Cap s (z t) r) (dh : ∀ t u, Cap s (z t-z u) (D*δ t u))
    (tiny : gain C s*(6*tripleR (gain C s) r) < 1/2) : MetricFamily s δ j :=
  metric_controlled (X:=fun t x => (j t x).1.1) m hc hs hr hd ex h dh
    (volume_small_implies_inverse_small (gain_nonneg hc s) hr tiny) tiny

theorem hamiltonian_family (κ e μ : ℝ) {z : ι → Freq → Raw}
    (m : Moment C) (hc : 0 ≤ C) (hs : 4 ≤ s) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (a : JetFamily s δ j) (ex : ∀ t, RawRep (fun x => (j t x).1.1) (z t))
    (h : ∀ t, Cap s (z t) r) (dh : ∀ t u, Cap s (z t-z u) (D*δ t u))
    (tiny : gain C s*(6*tripleR (gain C s) r) < 1/2) :
    Controlled s δ (fun t x => continuumDensity κ e μ (j t x)) :=
  density_control κ e μ hs a (metric_from_slots m hc hs hr hd ex h dh tiny)

#print axioms density_control
#print axioms metric_from_slots
#print axioms hamiltonian_family
end EMKG.Uniform.Series
