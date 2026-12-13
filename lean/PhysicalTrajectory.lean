import Coupling
import PhysicalRegular
import Ellipticity

/-! Conditional positive energy estimate for the actual Hamiltonian.
The symbol identities, chart/jet bootstrap and aggregate forcing estimate
are exposed as hypotheses. No coefficient bound or reduced equation for the
numerical path is an input. -/
noncomputable section
namespace EMKG.Full
open Set Repair.Wave Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (q N coeff wave)

variable {G : Type*} (T : Shifts G) (h κ e μ : ℝ)
  (u : ℝ → Phase G) (ref source : ℝ → Fin 10 → State G)
  (cRef : ℝ → Metric G) (βRef : ℝ → Shift G)

def error :=
  jetError T (2*h)⁻¹ (coeff κ) (wave κ) (config u) (moment u) ref

def forcing :=
  jetForcing T (2*h)⁻¹ (coeff κ) (wave κ) (config u) (moment u)
    (fun s => matter T h e μ (u s).2) ref source cRef βRef

structure Tube (S : Set V) (R : ℝ) (t : ℝ) : Prop where
  chart : ∀ x, config u t x ∈ S
  momentum : ∀ x, ‖moment u t x‖ ≤ R
  centered : ∀ x i, ‖Y T (2*h)⁻¹ (config u t) x i‖ ≤ R
  complement : ∀ x i, ‖Z T (2*h)⁻¹ (config u t) x i‖ ≤ R

def OnShell [Fintype G] (t : ℝ) : Prop :=
  ∃ a : Phase G, HasDerivAt u a t ∧ Relative.Canonical (H T h κ e μ) omega (u t) a

/-- All grid-dependent hypotheses of the uncommuted interval estimate. -/
def Estimate (S : Set V) (R K r : ℝ) (ω : Fin 10 → ℝ) [Fintype G] : Prop :=
  ∀ (A ε τ t : ℝ), h ≠ 0 → e ≠ 0 → Commuting T → (∀ k, 0 ≤ ω k) → 0 ≤ A →
    (∀ s ∈ Icc 0 τ, OnShell T h κ e μ u s) →
    (∀ s ∈ Icc 0 τ, Tube T h u S R s) →
    (∀ s ∈ Icc 0 τ, ∀ k, EvolutionAt (fun v => ref v k)
      (rhs T (2*h)⁻¹ (cRef s) (βRef s) (ref s k) (source s k)) s) →
    (∀ s ∈ Ico 0 τ, totalNormSq ω (forcing T h κ e μ u ref source cRef βRef s) ≤
      A * totalNormSq ω (error T h κ u ref s) + ε ^ 2) →
    t ∈ Icc 0 τ →
    r * totalNormSq ω (error T h κ u ref t) + ε ^ 2 ≤
      (13 * K * totalNormSq ω (error T h κ u ref 0) + ε ^ 2) *
        Real.exp (164 * K * ((1 + A) / r) * t)

set_option maxHeartbeats 1600000 in
theorem physical_trajectory (κ : ℝ) (S : Set V) (R : ℝ) (hc : IsCompact S)
    (hv : Convex ℝ S) (hp : ∀ X ∈ S, (q X).PosDef) (hn : ∀ X ∈ S, 0 < N X)
    (symbols : ∀ X ∈ S, Match (coeff κ) (wave κ) X) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ r ≤ 1 ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h e μ : ℝ) (u : ℝ → Phase G)
        (ref source : ℝ → Fin 10 → State G) (cRef : ℝ → Metric G) (βRef : ℝ → Shift G)
        (ω : Fin 10 → ℝ), Estimate T h κ e μ u ref source cRef βRef S R K r ω := by
  have hd (X : V) (hx : X ∈ S) := (hp X hx).det_pos
  obtain ⟨r, hr, hr', hell⟩ := Physical.uniform_ellipticity S hc hp hn
  obtain ⟨C,hC⟩ := Physical.wave_chart_control κ S hc hv hd
  obtain ⟨B,hB,hR,hvel⟩ := Physical.uniform_velocity κ S hc hd hn R
  have hk : 1 ≤ C * B + 2 * (C * B) ^ 2 := by
    have hc' := hC.one
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hB), sq_nonneg (C*B)]
  refine ⟨_, r, hk, hr, hr', ?_⟩
  intro G _ T h e μ u ref source cRef βRef ω A ε τ t hh he ht hω hA hu htube href hf hs
  have hx (s : ℝ) (hτ : s ∈ Icc 0 τ) (x : G) := (htube s hτ).chart x
  have hD (s : ℝ) (hτ : s ∈ Icc 0 τ) (x : G) := hd _ (hx s hτ x)
  have hN (s : ℝ) (hτ : s ∈ Icc 0 τ) (x : G) := hn _ (hx s hτ x)
  refine hamiltonian_trajectory_bound T (2*h)⁻¹ (coeff κ) (wave κ) (config u) (moment u)
    t (fun s => matter T h e μ (u s).2) ref source cRef βRef ω ht hω hr hr' hA ?_
    (fun s hτ x => Physical.coeff_regular κ _ (hD s hτ x) (hN s hτ x))
    (fun s hτ x => stress_regular T h e μ _ x _ (hD s hτ x))
    (fun s hτ x => Physical.wave_gauge_regular κ _ (hD s hτ x) (hN s hτ x))
    (fun s hτ x => symbols _ (hx s hτ x)) href
    (fun s hτ i j x => Physical.wave_metric_regular κ _ (hD s hτ x) (hN s hτ x) i j)
    ?_ (fun s hτ x => hell _ (hx s hτ x)) hf hs
  · intro s hτ
    obtain ⟨a, ha, heq⟩ := hu s hτ
    exact gravitational_law T h κ e μ hh he u a s ha heq fun x => ⟨hD s hτ x, hN s hτ x⟩
  · intro s hτ
    have b := htube s hτ
    exact Physical.wave_bounds T (2*h)⁻¹ κ (config u) (moment u) s S C B hC hB b.chart
      (fun x i => (b.centered x i).trans hR) (fun x i => (b.complement x i).trans hR)
      (fun x => hvel _ (b.chart x) _ (b.momentum x) _ (b.centered x))

#print axioms physical_trajectory
end EMKG.Full
