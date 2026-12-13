import Projection

/-! A direct periodic path estimate for the mean-zero Poisson solve.
The squared norms are sums. Dividing both sides by the number of sites
gives the identical constants for mesh means. -/
noncomputable section
namespace Repair.PoissonBound
open Repair.Projection

variable {D : Type*} [Fintype D] [DecidableEq D] {L : ℕ} [NeZero L]

abbrev Grid (D : Type*) (L : ℕ) := D → ZMod L

/-- At most L positive steps in each direction suffice. This lemma
only uses a one-sided bound on increments, with no absolute values. -/
theorem path (F : Grid D L → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (step : ∀ i z, F z - F (z + axis L i) ≤ C) (y : Grid D L) :
    F 0 - F y ≤ Fintype.card D * (L : ℝ) * C := by
  have seg (i : D) (n : ℕ) (z : Grid D L) :
      F z - F (z + n • axis L i) ≤ (n : ℝ) * C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
      linarith [step i (z + n • axis L i)]
  let a := fun i => (y i).val • axis L i
  have HA (S : Finset D) :
      F 0 - F (∑ i ∈ S, a i) ≤ (S.card : ℝ) * L * C := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hn ih =>
      rw [Finset.sum_insert hn, add_comm (a i), Finset.card_insert_of_notMem hn, Nat.cast_succ]
      have h := seg i (y i).val (∑ j ∈ S, a j)
      have h' : ((y i).val : ℝ) ≤ L := by exact_mod_cast (ZMod.val_lt (y i)).le
      change F _ - F (_ + a i) ≤ _ at h
      linarith [mul_le_mul_of_nonneg_right h' hc]
  have HB : (∑ i, a i) = y := by
    ext j
    have happ (i : D) : a i j = (y i).val • (axis L i j) := rfl
    simp [Finset.sum_apply, happ, axis, nsmul_eq_mul]
  simpa only [HB, Finset.card_univ] using HA Finset.univ

def power (f : Grid D L → ℝ) : ℝ := ∑ x, (f x) ^ 2
def edges (u : Grid D L → ℝ) : ℝ :=
  ∑ i : D, ∑ x, (u (x + axis L i) - u x) ^ 2
def pairing (u g : Grid D L → ℝ) (z : Grid D L) : ℝ :=
  ∑ x, u (x + z) * g x

theorem one_step (u g : Grid D L → ℝ) (i : D) (z : Grid D L) :
    pairing u g z - pairing u g (z + axis L i) ≤ Real.sqrt (edges u) * Real.sqrt (power g) := by
  let f := fun x => u (x + z) - u (x + z + axis L i)
  have he : (∑ x, f x ^ 2) ≤ edges u := by
    have h := Equiv.sum_comp (Equiv.addRight z)
      (fun x => (u (x + axis L i) - u x) ^ 2)
    simp only [Equiv.coe_addRight] at h
    unfold f
    simp_rw [sub_sq_comm (u (_ + z)) (u (_ + z + axis L i))]
    rw [h]
    exact Finset.single_le_sum (f := fun j => ∑ x, (u (x + axis L j) - u x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [pairing, ← Finset.sum_sub_distrib, ← sub_mul, ← add_assoc]
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _))

/-- A dual Poincaré inequality from the paths and Cauchy–Schwarz. -/
theorem pairing_bound (u g : Grid D L → ℝ) (hu : ∑ x, u x = 0) :
    (∑ x, u x * g x) ≤ Fintype.card D * (L : ℝ) *
      (Real.sqrt (edges u) * Real.sqrt (power g)) := by
  have h0 : ∑ y, pairing u g y = 0 := by
    unfold pairing
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    have hi := Equiv.sum_comp (Equiv.addLeft x) u
    simp only [Equiv.coe_addLeft] at hi
    rw [← Finset.sum_mul, hi, hu, zero_mul]
  have H := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    path (pairing u g) _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (one_step u g) y
  rw [Finset.sum_sub_distrib, h0, sub_zero, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ] at H
  have hn : (0 : ℝ) < Fintype.card (Grid D L) := by positivity
  simpa only [pairing, add_zero] using le_of_mul_le_mul_left H hn

theorem electric_bound (u g : Grid D L → ℝ) (h : ℝ) (hn : h ≠ 0)
    (hu : ∑ x, u x = 0) (heq : ∀ x, lap (axis L) u x = -(h ^ 2) * g x) :
    (∑ i : D, power (Projection.gradient (axis L) h u i)) ≤
      ((Fintype.card D : ℝ) * L * h) ^ 2 * power g := by
  have he : edges u = h ^ 2 * ∑ x, u x * g x := by
    have H := lap_energy (axis L) u
    simp_rw [heq, ← mul_assoc, mul_comm (u _) (-(h ^ 2)), mul_assoc (-(h ^ 2))]
      at H
    rw [← Finset.mul_sum] at H
    unfold edges
    linarith
  have hp : 0 ≤ power g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu' : 0 ≤ edges u :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : (∑ i : D, power (Projection.gradient (axis L) h u i)) = edges u / h ^ 2 := by
    simp only [power, Projection.gradient, div_pow, edges, ← Finset.sum_div]
  rw [hh, div_le_iff₀ (sq_pos_of_ne_zero hn)]
  rcases hu'.eq_or_lt with hz | hz
  · rw [← hz]
    positivity
  have H := mul_le_mul_of_nonneg_left (pairing_bound u g hu) (sq_nonneg h)
  rw [← he] at H
  have H2 := pow_le_pow_left₀ hu' H 2
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu', Real.sq_sqrt hp] at H2
  apply le_of_mul_le_mul_left _ hz
  nlinarith only [H2]

/-- A word enumerates the axes of successive forward differences. -/
def jet (h : ℝ) : List D → (Grid D L → ℝ) → Grid D L → ℝ
  | [], u => u
  | i :: w, u => Projection.gradient (axis L) h (jet h w u) i

omit [Fintype D] [NeZero L] in
theorem commute_gradient (h : ℝ) (u : Grid D L → ℝ) (j : D) (w : List D) :
    jet h w (Projection.gradient (axis L) h u j) =
      Projection.gradient (axis L) h (jet h w u) j := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [jet, ih, jet]
    ext x
    simp only [Projection.gradient]
    rw [add_right_comm x (axis L i) (axis L j)]
    ring

omit [NeZero L] in
theorem lap_step (h : ℝ) (i : D) (u : Grid D L → ℝ) (x : Grid D L) :
    lap (axis L) (Projection.gradient (axis L) h u i) x =
      Projection.gradient (axis L) h (lap (axis L) u) i x := by
  simp only [lap, Projection.gradient, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_right_comm x (axis L j) (axis L i), sub_add_eq_add_sub]
  ring

theorem jet_mean (h : ℝ) (u : Grid D L → ℝ) (hu : ∑ x, u x = 0) (w : List D) :
    ∑ x, jet h w u x = 0 := by
  cases w with
  | nil => exact hu
  | cons i w =>
    have H := Equiv.sum_comp (Equiv.addRight (axis L i)) (jet h w u)
    simp only [Equiv.coe_addRight] at H
    simp only [jet, Projection.gradient, ← Finset.sum_div, Finset.sum_sub_distrib, H,
      sub_self, zero_div]

omit [NeZero L] in
theorem jet_equation (h : ℝ) (u g : Grid D L → ℝ)
    (heq : ∀ x, lap (axis L) u x = -(h ^ 2) * g x) (w : List D) (x : Grid D L) :
    lap (axis L) (jet h w u) x = -(h ^ 2) * jet h w g x := by
  induction w generalizing x with
  | nil => exact heq x
  | cons i w ih =>
    rw [jet, lap_step, Projection.gradient, ih, ih, jet, Projection.gradient]
    ring

theorem jet_estimate (h : ℝ) (hn : h ≠ 0) (u g : Grid D L → ℝ)
    (hu : ∑ x, u x = 0) (heq : ∀ x, lap (axis L) u x = -(h ^ 2) * g x)
    (w : List D) :
    (∑ i : D, power (jet h w (Projection.gradient (axis L) h u i))) ≤
      ((Fintype.card D : ℝ) * L * h) ^ 2 * power (jet h w g) := by
  simp_rw [commute_gradient]
  exact electric_bound _ _ h hn (jet_mean h u hu w) (jet_equation h u g heq w)

/-- This holds for any finite collection of difference words. Taking
one word per multi-index up to m gives the paper's squared H_h^m estimate.
The constant depends only on dimension and the period 2π. -/
theorem sobolev_estimate (h : ℝ) (hn : h ≠ 0) (period : L * h = 2 * Real.pi)
    (u g : Grid D L → ℝ) (hu : ∑ x, u x = 0)
    (heq : ∀ x, lap (axis L) u x = -(h ^ 2) * g x) (W : Finset (List D)) :
    (∑ w ∈ W, ∑ i : D, power (jet h w (Projection.gradient (axis L) h u i))) ≤
      ((Fintype.card D : ℝ) * (2 * Real.pi)) ^ 2 * ∑ w ∈ W, power (jet h w g) := by
  rw [← period, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => jet_estimate h hn u g hu heq w

/-- Apply directly to the electric correction furnished by
Projection.gauss_projection. Its divergence is minus the supplied
residual. No assumption on derivatives of the solution is required. -/
theorem gauss_estimate (h : ℝ) (hn : h ≠ 0) (period : L * h = 2 * Real.pi)
    (E : D → Grid D L → ℝ) (ρ u : Grid D L → ℝ) (hu : ∑ x, u x = 0)
    (exactGauss : ∀ x, divE (axis L) h (E + Projection.gradient (axis L) h u) x + ρ x = 0)
    (W : Finset (List D)) :
    (∑ w ∈ W, ∑ i : D, power (jet h w (Projection.gradient (axis L) h u i))) ≤
      ((Fintype.card D : ℝ) * (2 * Real.pi)) ^ 2 *
        ∑ w ∈ W, power (jet h w (divE (axis L) h E + ρ)) := by
  apply sobolev_estimate h hn period u _ hu _ W
  intro x
  have H := exactGauss x
  rw [corrected_divergence] at H
  have h' : lap (axis L) u x / h ^ 2 = -(divE (axis L) h E x + ρ x) := by linarith
  rw [div_eq_iff (pow_ne_zero 2 hn)] at h'
  rw [h', Pi.add_apply]
  ring

/-- Existence, exact cancellation and mesh-uniform bounds for the same
two-field initialization, including the case of zero scalar amplitude.
The residual on the right is formed after the scalar change and before
the electric correction. -/
theorem controlled_transfer (h e C : ℝ) (hn : h ≠ 0) (period : L * h = 2 * Real.pi)
    (hC : 0 ≤ C) (p φ : Grid D L → Plane) (E : D → Grid D L → ℝ)
    (a : Plane) (ha : sqNorm a = 1) (quad : |meanCharge p φ| ≤ C * h ^ 4) :
    ∃ (σ t : ℝ) (u : Grid D L → ℝ), σ ^ 2 = 1 ∧ |t| ≤ Real.sqrt C * h ^ 2 ∧
      (meanCharge p φ = 0 → t = 0) ∧ (∑ x, u x) = 0 ∧
      let ρ := fun x => e * charge (changeP (p x) a t) (changePhi (φ x) a σ t)
      (∀ x, divE (axis L) h (E + Projection.gradient (axis L) h u) x + ρ x = 0) ∧
      ∀ W : Finset (List D),
        (∑ w ∈ W, ∑ i : D, power (jet h w (Projection.gradient (axis L) h u i))) ≤
        ((Fintype.card D : ℝ) * (2 * Real.pi)) ^ 2 *
          ∑ w ∈ W, power (jet h w (divE (axis L) h E + ρ)) := by
  obtain ⟨σ, t, u, hs, ht, hz, hu, hg⟩ :=
    torus_transfer L h e C hn hC p φ E a ha quad
  refine ⟨σ, t, u, hs, ht, hz, hu, hg, ?_⟩
  exact gauss_estimate h hn period E _ u hu hg

#print axioms path
#print axioms one_step
#print axioms pairing_bound
#print axioms electric_bound
#print axioms commute_gradient
#print axioms lap_step
#print axioms jet_mean
#print axioms jet_equation
#print axioms jet_estimate
#print axioms sobolev_estimate
#print axioms gauss_estimate
#print axioms controlled_transfer
end Repair.PoissonBound
