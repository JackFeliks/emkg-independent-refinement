import PhysicalCost

/-! The undifferentiated configuration error. The reference velocity may
depart from the Hamiltonian velocity by a specified array at the test time.
Both local observations must lie in the same fixed compact convex region. -/
noncomputable section
namespace EMKG.Full
open Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave)
open scoped RealInnerProductSpace

def configSq {G : Type*} [Fintype G] (y z : Phase G) : ℝ :=
  ∑ x, ‖y.1.1 x - z.1.1 x‖ ^ 2

private theorem config_pair (x a b r : V) (d K : ℝ)
    (hx : ‖x‖ ≤ d) (hv : ‖a - b‖ ≤ K * d) :
    2 * ⟪x, a - (b + r)⟫ ≤ (2*K + 1) * d^2 + ‖r‖^2 := by
  rw [← sub_sub]
  have h := (le_abs_self _).trans (abs_real_inner_le_norm x (a-b-r))
  have hs := (norm_sub_le (a-b) r).trans (add_le_add_left hv ‖r‖)
  have he := h.trans (mul_le_mul hx hs (norm_nonneg _) ((norm_nonneg _).trans hx))
  linarith only [he, sq_nonneg (d - ‖r‖)]

/-- The velocity of the configuration is uniformly Lipschitz with respect
to the observed slots. No derivative of the error beyond Y is used here. -/
theorem config_velocity (U : Region) (κ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (y z : Phase G),
      Inside T h U y → Inside T h U z → ∀ x,
      ‖xdot T (2*h)⁻¹ (coeff κ) y.1.1 y.1.2 x - xdot T (2*h)⁻¹ (coeff κ) z.1.1 z.1.2 x‖ ≤
        K * localError T h y z x := by
  let F : Jet → V := fun j => jetVelocity κ j.2.1
  have hd : ContDiffOn ℝ 1 F U.S := by
    intro j hj
    have H : ContDiffAt ℝ 1 (fun k : Jet => k) j := contDiffAt_id
    exact ((jetVelocity_order 1 κ j.2.1 (U.hs j hj).1 (U.hs j hj).2).comp j
      H.snd.fst).contDiffWithinAt
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero U.hv U.hc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro G _ T h y z hy hz x
  have H := hK.norm_sub_le (hy x) (hz x)
  rw [slots_sub_norm, slots_eq, slots_eq] at H
  exact H

set_option maxHeartbeats 1500000 in
theorem config_rate (U : Region) (κ : ℝ)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : Type} [Fintype G] (T : Shifts G) (h e μ : ℝ)
      (u v : ℝ → Phase G) (r : G → V) (t : ℝ),
      h ≠ 0 → e ≠ 0 → OnShell T h κ e μ u t → Inside T h U (u t) → Inside T h U (v t) →
      (∀ x, HasDerivAt (fun s => config v s x)
        (xdot T (2*h)⁻¹ (coeff κ) (config v t) (moment v t) x + r x) t) →
      ∃ p : ℝ, HasDerivAt (fun s => configSq (u s) (v s)) p t ∧
        p ≤ C * defectSq T h (u t-v t) + ∑ x, ‖r x‖^2 := by
  obtain ⟨K,hK,hlip⟩ := config_velocity U κ
  refine ⟨2*K+1, by positivity, ?_⟩
  intro G _ T h e μ u v r t hh he hu hx hy hr
  have b := tube_of_inside T h u U t hx
  have good (x : G) := U.good _ (b.chart x)
  obtain ⟨a, ha, heq⟩ := hu
  have hH := gravitational_law T h κ e μ hh he u a t ha heq good
  have hcanon := canonical_of_variation T (2*h)⁻¹ (coeff κ) (wave κ)
    (matter T h e μ (u t).2) (config u) (moment u) t hH
    (fun x => Physical.coeff_regular κ _ (good x).1 (good x).2)
    (fun x => stress_regular T h e μ _ x _ (good x).1)
    (fun x => Physical.wave_gauge_regular κ _ (good x).1 (good x).2)
    (fun x => symbols _ (b.chart x))
  have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset G))
    (fun x _ => ((hcanon.qrate x).fun_sub (hr x)).norm_sq)
  refine ⟨_, hd, ?_⟩
  unfold defectSq mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => config_pair _ _ _ (r x) (localError T h (u t) (v t) x)
    K (X_le_local T h _ _ x) (hlip T h _ _ hx hy x)

end EMKG.Full
#print axioms EMKG.Full.config_rate
