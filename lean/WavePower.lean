import WaveEnergy
import Mathlib.Analysis.ODE.Gronwall

/-!
Interval estimate for the differentiated wave system. The index set can
enumerate tensor components and difference multi-indices together. Use
Frobenius multiplicities and the mesh volume in the nonnegative weights.
Only the aggregate squared forcing norm is bounded. The proof allows
coupling between components and orders in this forcing.
-/
noncomputable section
namespace Repair.Wave
open Finset Set Real

variable {ι J : Type*} [Fintype ι] [Fintype J]

def totalNormSq (ω : J → ℝ) (q : J → State ι) := ∑ j, ω j * normSq (q j)

def totalEnergy (ω : J → ℝ) (c : Metric ι) (q : J → State ι) :=
  ∑ j, ω j * energy c (q j)

def totalRate (ω : J → ℝ) (c dc : Metric ι) (q r : J → State ι) :=
  ∑ j, ω j * rate c dc (q j) (r j)

theorem total_coercive (ω : J → ℝ) (c : Metric ι) (q : J → State ι)
    (μ : ℝ) (hω : ∀ j, 0 ≤ ω j) (hμ : μ ≤ 1)
    (hell : ∀ x (v : Axis → ℝ), μ * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, c i j x * v i * v j) :
    μ * totalNormSq ω q ≤ totalEnergy ω c q := by
  unfold totalNormSq totalEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (coercive c (q j) μ hμ hell) (hω j)

theorem total_energy_le (ω : J → ℝ) (c : Metric ι) (q : J → State ι)
    {L : ℝ} (hω : ∀ j, 0 ≤ ω j) (hL : 1 ≤ L) (hc : ∀ i j x, |c i j x| ≤ L) :
    totalEnergy ω c q ≤ 13 * L * totalNormSq ω q := by
  unfold totalNormSq totalEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm, mul_assoc (13 : ℝ)]
  exact mul_le_mul_of_nonneg_left (energy_le c (q j) hL hc) (hω j)

theorem total_hasDerivAt (ω : J → ℝ) (c : ℝ → Metric ι) (dc : Metric ι)
    (q : ℝ → J → State ι) (r : J → State ι) (t : ℝ)
    (hs : ∀ i j, c t i j = c t j i)
    (hc : ∀ i j x, HasDerivAt (fun s => c s i j x) (dc i j x) t)
    (hq : ∀ j, EvolutionAt (fun s => q s j) (r j) t) :
    HasDerivAt (fun s => totalEnergy ω (c s) (q s))
      (totalRate ω (c t) dc (q t) r) t := by
  unfold totalEnergy totalRate
  apply HasDerivAt.fun_sum
  intro j _
  exact (energy_hasDerivAt c dc (fun s => q s j) (r j) t hs hc (hq j)).const_mul (ω j)

theorem total_rate_bound (ω : J → ℝ) (T : Axis → Equiv.Perm ι) (a : ℝ)
    (c dc : Metric ι) (β : Shift ι) (q f : J → State ι)
    {L : ℝ} (hω : ∀ j, 0 ≤ ω j) (h : Bounds T a c dc β L) :
    totalRate ω c dc q (fun j => rhs T a c β (q j) (f j)) ≤
      164 * L * (totalNormSq ω q + totalNormSq ω f) := by
  unfold totalRate totalNormSq
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_add, mul_left_comm (164 * L)]
  exact mul_le_mul_of_nonneg_left (energyRate_bound T a c dc β (q j) (f j) h) (hω j)

/-- Comparison applied to E + r² avoids division by an error norm,
including at times where that norm vanishes. -/
private theorem comparison {E dE N F : ℝ → ℝ} {μ L A r τ t : ℝ}
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hder : ∀ s ∈ Icc 0 τ, HasDerivAt E (dE s) s)
    (hrate : ∀ s ∈ Ico 0 τ, dE s ≤ 164 * L * (N s + F s))
    (hell : ∀ s ∈ Icc 0 τ, μ * N s ≤ E s)
    (hupper : E 0 ≤ 13 * L * N 0)
    (hf : ∀ s ∈ Ico 0 τ, F s ≤ A * N s + r ^ 2)
    (ht : t ∈ Icc 0 τ) :
    μ * N t + r ^ 2 ≤
      (13 * L * N 0 + r ^ 2) * exp (164 * L * ((1 + A) / μ) * t) := by
  let G := fun s => E s + r ^ 2
  have hd (s : ℝ) (hs : s ∈ Icc 0 τ) : HasDerivAt G (dE s) s := (hder s hs).add_const _
  have hcont : ContinuousOn G (Icc 0 τ) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hbound (s : ℝ) (hs : s ∈ Ico 0 τ) :
      dE s ≤ 164 * L * ((1 + A) / μ) * G s + 0 := by
    have hc := hell s ⟨hs.1, hs.2.le⟩
    have h₁ : μ * (N s + F s) ≤ (1 + A) * (E s + r ^ 2) := by
      have ha : μ ≤ 1 + A := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left (hf s hs) hμ.le,
        mul_le_mul_of_nonneg_left hc (show 0 ≤ 1 + A by positivity),
        mul_le_mul_of_nonneg_right ha (sq_nonneg r)]
    have h₂ : N s + F s ≤ (1 + A) / μ * G s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]
      exact h₁
    rw [add_zero, mul_assoc (164 * L)]
    exact (hrate s hs).trans (mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (by norm_num) (zero_le_one.trans hL)))
  have hinit : G 0 ≤ 13 * L * N 0 + r ^ 2 := add_le_add_left hupper _
  have hg := le_gronwallBound_of_liminf_deriv_right_le hcont
    (fun s hs _ hr =>
      ((hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt (s := Ici s)).liminf_right_slope_le hr)
    hinit hbound t ht
  rw [gronwallBound_ε0, sub_zero] at hg
  exact (add_le_add_left (hell t ht) _).trans hg

/-- The integrated wave estimate for an arbitrary finite family, with
no mesh factor in the growth exponent. β, c, dc, q and f may all vary
in time. The forcing bound is on the weighted sum across the family. -/
theorem weighted_trajectory_bound (ω : J → ℝ) (T : Axis → Equiv.Perm ι) (a : ℝ)
    (c dc : ℝ → Metric ι) (β : ℝ → Shift ι) (q f : ℝ → J → State ι)
    {μ L A r τ t : ℝ} (hω : ∀ j, 0 ≤ ω j)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ s ∈ Icc 0 τ, Bounds T a (c s) (dc s) (β s) L)
    (hc : ∀ s ∈ Icc 0 τ, ∀ i j x, HasDerivAt (fun u => c u i j x) (dc s i j x) s)
    (hq : ∀ s ∈ Icc 0 τ, ∀ j, EvolutionAt (fun u => q u j)
      (rhs T a (c s) (β s) (q s j) (f s j)) s)
    (hell : ∀ s ∈ Icc 0 τ, ∀ x (v : Axis → ℝ), μ * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, c s i j x * v i * v j)
    (hf : ∀ s ∈ Ico 0 τ, totalNormSq ω (f s) ≤ A * totalNormSq ω (q s) + r ^ 2)
    (ht : t ∈ Icc 0 τ) :
    μ * totalNormSq ω (q t) + r ^ 2 ≤
      (13 * L * totalNormSq ω (q 0) + r ^ 2) * exp (164 * L * ((1 + A) / μ) * t) := by
  have h₀ := h 0 ⟨le_rfl, ht.1.trans ht.2⟩
  let v := fun s j => rhs T a (c s) (β s) (q s j) (f s j)
  exact comparison (E := fun s => totalEnergy ω (c s) (q s))
    (dE := fun s => totalRate ω (c s) (dc s) (q s) (v s))
    (N := fun s => totalNormSq ω (q s)) (F := fun s => totalNormSq ω (f s))
    hμ hμ' h₀.one hA
    (fun s hs => total_hasDerivAt ω c (dc s) q (v s) s (h s hs).symm (hc s hs) (hq s hs))
    (fun s hs => total_rate_bound ω T a (c s) (dc s) (β s) (q s) (f s) hω
      (h s ⟨hs.1, hs.2.le⟩))
    (fun s hs => total_coercive ω (c s) (q s) μ hω hμ' (hell s hs))
    (total_energy_le ω (c 0) (q 0) hω h₀.one h₀.size) hf ht

/-- Single-component specialization. -/
theorem trajectory_bound (T : Axis → Equiv.Perm ι) (a : ℝ)
    (c dc : ℝ → Metric ι) (β : ℝ → Shift ι) (q f : ℝ → State ι)
    {μ L A r τ t : ℝ} (hμ : 0 < μ) (hμ' : μ ≤ 1) (hA : 0 ≤ A)
    (h : ∀ s ∈ Icc 0 τ, Bounds T a (c s) (dc s) (β s) L)
    (hc : ∀ s ∈ Icc 0 τ, ∀ i j x, HasDerivAt (fun u => c u i j x) (dc s i j x) s)
    (hq : ∀ s ∈ Icc 0 τ, EvolutionAt q (rhs T a (c s) (β s) (q s) (f s)) s)
    (hell : ∀ s ∈ Icc 0 τ, ∀ x (v : Axis → ℝ), μ * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, c s i j x * v i * v j)
    (hf : ∀ s ∈ Ico 0 τ, normSq (f s) ≤ A * normSq (q s) + r ^ 2)
    (ht : t ∈ Icc 0 τ) :
    μ * normSq (q t) + r ^ 2 ≤
      (13 * L * normSq (q 0) + r ^ 2) * exp (164 * L * ((1 + A) / μ) * t) := by
  simpa [totalNormSq] using weighted_trajectory_bound (fun _ : Unit => (1 : ℝ))
    T a c dc β (fun s _ => q s) (fun s _ => f s) (r := r)
    (fun _ => zero_le_one) hμ hμ' hA h hc (fun s hs _ => hq s hs) hell
    (by simpa [totalNormSq] using hf) ht

#print axioms total_coercive
#print axioms total_energy_le
#print axioms total_hasDerivAt
#print axioms total_rate_bound
#print axioms weighted_trajectory_bound
#print axioms trajectory_bound
end Repair.Wave
