import PhysicalCost
import ConfigRate
import Recovery
import ObservedRecovery
import Driven

/-! Positive undifferentiated gravity estimate driven solely by matter
observation error and reference residuals. Coefficients and time-growth
constants are fixed before the grid. The coupled Hamiltonian equations
are the only evolution assumption on the numerical trajectory. -/
noncomputable section
namespace EMKG.Full
open Set Repair.JetVariation Repair.Wave
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)
  (u v : ℝ → Phase G) (g : ℝ → Fin 10 → State G) (r : ℝ → G → V)

def matterSq (y z : Phase G) :=
  ∑ x, ‖MatterLift.extract T h x (y.2-z.2)‖^2

def sizeSq (t : ℝ) :=
  gravitySq T h κ u v t + configSq (u t) (v t)

def augmented (t : ℝ) :=
  positive T h κ u v t + configSq (u t) (v t)

def inputSq (t : ℝ) :=
  matterSq T h (u t) (v t) + residualSq T h κ e μ v g t + ∑ x, ‖r t x‖^2

structure Comparison (U : Region) (L t : ℝ) : Prop where
  canonical : OnShell T h κ e μ u t
  actual : Inside T h U (u t)
  reference : Inside T h U (v t)
  waveLaw : Reference T h κ v g L t
  configLaw : ∀ x, HasDerivAt (fun s => config v s x)
    (xdot T (2*h)⁻¹ (coeff κ) (config v t) (moment v t) x + r t x) t

theorem recover_observation (U : Region) (κ : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ), Inside T h U (u t) → Inside T h U (v t) →
      defectSq T h (u t-v t) ≤ B * (sizeSq T h κ u v t + matterSq T h (u t) (v t)) := by
  obtain ⟨C,_,hC⟩ := Physical.uniform_recovery κ U.chart U.R U.compact U.convex hp
    (fun X hX => (U.good X hX).2) symbols
  refine ⟨1 + 3*C^2, by positivity, ?_⟩
  intro G _ T h u v t hu hv
  have b := tube_of_inside T h u U t hu
  have d := tube_of_inside T h v U t hv
  have he : lowerSq T h (u t) (v t) = configSq (u t) (v t) + matterSq T h (u t) (v t) := by
    simp only [lowerSq, configSq, matterSq, Finset.sum_add_distrib]
  unfold sizeSq
  rw [add_assoc, ← he]
  exact defect_recovery T h κ u v t C (fun x =>
    hC _ _ _ _ _ _ (b.chart x) (d.chart x) (b.momentum x) (d.momentum x)
      (b.centered x) (d.centered x))

theorem equivalence (U : Region) (κ : ℝ) (hp : ∀ X ∈ U.chart, (q X).PosDef) :
    ∃ m B : ℝ, 0 < m ∧ 1 ≤ B ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (t : ℝ), Inside T h U (u t) →
      m * sizeSq T h κ u v t ≤ augmented T h κ u v t ∧
      augmented T h κ u v t ≤ B * sizeSq T h κ u v t := by
  obtain ⟨m,hm,hm',hell⟩ := Physical.uniform_ellipticity U.chart U.compact hp
    (fun X hX => (U.good X hX).2)
  obtain ⟨B,hB⟩ := Physical.wave_chart_control κ U.chart U.compact U.convex
    (fun X hX => (U.good X hX).1)
  have hB' : 1 ≤ 13 * B := by linarith [hB.one]
  refine ⟨m,13*B,hm,hB',?_⟩
  intro G _ T h u v t hu
  have b := tube_of_inside T h u U t hu
  let E := error T h κ u (readout T h κ v) t
  have lo := total_coercive (fun _ => 1) (speed κ u t) E m (fun _ => le_rfl.trans zero_le_one)
    hm' (fun x => hell _ (b.chart x))
  have hi := total_energy_le (fun _ => 1) (speed κ u t) E (fun _ => zero_le_one) hB.one
    (fun i j x => hB.value (.inl (i,j)) _ (b.chart x))
  have hc : 0 ≤ configSq (u t) (v t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : totalNormSq (fun _ => 1) E = gravitySq T h κ u v t := by
    simp only [E, totalNormSq, one_mul, gravitySq]
  rw [hx] at lo hi
  unfold augmented sizeSq
  rw [mul_add, mul_add]
  exact ⟨add_le_add lo (mul_le_of_le_one_left hc hm'),
    add_le_add hi (le_mul_of_one_le_left hc hB')⟩

private theorem combine {K C D B F X O M Q A p q : ℝ}
    (hk : 1 ≤ K) (hc : 0 ≤ C) (hd : 0 ≤ D) (hb : 0 ≤ B)
    (hf : 0 ≤ F) (hx : 0 ≤ X) (hm : 0 ≤ M) (hq : 0 ≤ Q) (ha : 0 ≤ A)
    (h₁ : p ≤ 164*K*(F+(C*O+4*Q))) (h₂ : q ≤ D*O+A)
    (h₃ : O ≤ B*(F+X+M)) :
    p + q ≤ (164*K*(5+C*B)+D*B+1) * ((F+X)+(M+Q+A)) := by
  let S := (F+X)+(M+Q+A)
  have hs : F+X+M ≤ S := by unfold S; linarith
  have ho := h₃.trans (mul_le_mul_of_nonneg_left hs hb)
  have hfo : F+(C*O+4*Q) ≤ (5+C*B)*S := by
    have hu := mul_le_mul_of_nonneg_left ho hc
    unfold S at *
    linarith
  have kp : 0 ≤ K := zero_le_one.trans hk
  have hu := h₁.trans (mul_le_mul_of_nonneg_left hfo (by positivity))
  have hv := mul_le_mul_of_nonneg_left ho hd
  change _ ≤ _ * S
  have has : A ≤ S := by unfold S; linarith
  linarith only [hu, h₂, hv, has]

theorem gravity_differential (U : Region) (κ e μ L : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
      (u v : ℝ → Phase G) (g : ℝ → Fin 10 → State G) (r : ℝ → G → V) (t : ℝ),
      h ≠ 0 → e ≠ 0 → Commuting T → Comparison T h κ e μ u v g r U L t →
      DifferentiableAt ℝ (augmented T h κ u v) t ∧
      deriv (augmented T h κ u v) t ≤ D * (sizeSq T h κ u v t + inputSq T h κ e μ u v g r t) := by
  obtain ⟨K,C,hk,hc,rate⟩ := nonlinear_energy U κ e μ L hp symbols
  obtain ⟨D,hd,dX⟩ := config_rate U κ symbols
  obtain ⟨B,hb,recov⟩ := recover_observation U κ hp symbols
  have kp : 0 ≤ K := zero_le_one.trans hk
  refine ⟨164*K*(5+C*B)+D*B+1, by positivity, ?_⟩
  intro G _ T h u v g r t hh he ht b
  obtain ⟨hdiff,hp'⟩ := rate T h u v g t hh he ht b.canonical b.actual b.reference b.waveLaw
  obtain ⟨p,hpX,hbd⟩ := dX T h e μ u v (r t) t hh he b.canonical b.actual b.reference b.configLaw
  have hsum : HasDerivAt (augmented T h κ u v) (deriv (positive T h κ u v) t + p) t :=
    hdiff.hasDerivAt.fun_add hpX
  refine ⟨hsum.differentiableAt, ?_⟩
  rw [hsum.deriv]
  exact combine hk hc hd hb
    (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
    (show 0 ≤ configSq (u t) (v t) from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (show 0 ≤ matterSq T h (u t) (v t) from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp' hbd (recov T h u v t b.actual b.reference)

theorem gravity_interval (U : Region) (κ e μ L : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ m B D : ℝ, 0 < m ∧ 1 ≤ B ∧ 0 ≤ D ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ)
        (u v : ℝ → Phase G) (g : ℝ → Fin 10 → State G) (r : ℝ → G → V)
        (τ t M : ℝ), h ≠ 0 → e ≠ 0 → Commuting T →
        (∀ s ∈ Icc 0 τ, Comparison T h κ e μ u v g r U L s) →
        (∀ s ∈ Icc 0 τ, inputSq T h κ e μ u v g r s ≤ M) → t ∈ Icc 0 τ →
        m * sizeSq T h κ u v t + m*M ≤ (B * sizeSq T h κ u v 0 + m*M) * Real.exp (D/m*t) := by
  obtain ⟨m,B,hm,hB,equiv⟩ := equivalence U κ hp
  obtain ⟨D,hD,rate⟩ := gravity_differential U κ e μ L hp symbols
  refine ⟨m,B,D,hm,hB,hD,?_⟩
  intro G _ T h u v g r τ t M hh he ht hb hM hs
  apply driven_bound (augmented T h κ u v) (sizeSq T h κ u v) M m B D τ t hm hD _ hs
  intro s hτ
  obtain ⟨lo,hi⟩ := equiv T h u v s (hb s hτ).actual
  obtain ⟨hd,hr⟩ := rate T h u v g r s hh he ht (hb s hτ)
  exact ⟨lo,hi,hd,hr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM s hτ)) hD)⟩

#print axioms gravity_differential
#print axioms gravity_interval
end EMKG.Full
