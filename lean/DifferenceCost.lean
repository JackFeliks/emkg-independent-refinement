import JetWave

/-!
Cost of the explicit source in the equation for the difference of two
waves. Only derivatives of the reference trajectory occur here. All
sums are unnormalized. The same scalar coefficient error bounds apply
to the ten orthonormal coordinates of the gravitational state.
-/
noncomputable section
namespace Repair.JetVariation
open Repair.Wave Repair.Energy Finset
variable {G : Type*}

structure ReferenceBounds (T : I → Equiv.Perm G) (a : ℝ)
    (v : Fin 10 → State G) (L : ℝ) : Prop where
  dw : ∀ k i x, |D (T i) a (v k).w x| ≤ L
  dy : ∀ k i j x, |D (T i) a ((v k).y j) x| ≤ L
  dz : ∀ k i j x, |D (T i) a ((v k).z j) x| ≤ L
  rz : ∀ k i x, |R (T i) a ((v k).z i) x| ≤ L

private theorem abs_sum_three {w : I → ℝ} {M : ℝ} (h : ∀ i, |w i| ≤ M) :
    |∑ i, w i| ≤ 3 * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa [I, nsmul_eq_mul] using sum_le_card_nsmul univ (fun i => |w i|) M (fun i _ => h i)

private theorem abs_cost_product {b d C L t : ℝ} (hb : |b| ≤ C * t) (hd : |d| ≤ L) :
    |b * d| ≤ C * L * t := by
  rw [abs_mul, mul_right_comm C L t]
  exact mul_le_mul hb hd (abs_nonneg _) ((abs_nonneg _).trans hb)

private theorem drift_cost (T : I → Equiv.Perm G) (a : ℝ) (β β₀ : Shift G)
    (u : G → ℝ) (x : G) {C L t : ℝ}
    (hb : ∀ i, |β i x - β₀ i x| ≤ C * t) (hu : ∀ i, |D (T i) a u x| ≤ L) :
    |advect T a (β - β₀) u x| ≤ 3 * (C * L * t) := by
  apply abs_sum_three
  intro i
  exact abs_cost_product (hb i) (hu i)

variable [Fintype G]

private theorem mass_cost (u d r : G → ℝ) (M : ℝ)
    (h : ∀ x, |u x - d x| ≤ M * r x) :
    mass u ≤ 2 * M ^ 2 * mass r + 2 * mass d := by
  unfold mass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h x) 2
  rw [sq_abs] at hs
  nlinarith only [hs, sq_nonneg (u x - 2 * d x)]

private theorem component_cost (T : I → Equiv.Perm G) (a : ℝ)
    (c c₀ : Metric G) (β β₀ : Shift G) (v : Fin 10 → State G)
    (f g : State G) (r : G → ℝ) {C L : ℝ}
    (hc : ∀ i j x, |c i j x - c₀ i j x| ≤ C * r x)
    (hb : ∀ i x, |β i x - β₀ i x| ≤ C * r x)
    (hv : ReferenceBounds T a v L) (k : Fin 10) :
    normSq (differenceSource T a c c₀ β β₀ (v k) f g) ≤
      558 * (C * L) ^ 2 * mass r + 2 * normSq (difference f g) := by
  let u := differenceSource T a c c₀ β β₀ (v k) f g
  let d := difference f g
  have hw : mass u.w ≤ 2 * (15 * (C * L)) ^ 2 * mass r + 2 * mass d.w := by
    apply mass_cost
    intro x
    have h₁ := drift_cost T a β β₀ (v k).w x (fun i => hb i x) (fun i => hv.dw k i x)
    have h₂ := abs_sum_three fun i => abs_sum_three fun j =>
      abs_cost_product (hc i j x) (hv.dy k i j x)
    have h₃ := abs_sum_three fun i => abs_cost_product (hc i i x) (hv.rz k i x)
    simp only [u, d, differenceSource, difference, add_sub_cancel_right]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
    exact le_of_eq (by ring)
  have hy (j : I) : mass (u.y j) ≤ 2 * (3 * (C * L)) ^ 2 * mass r + 2 * mass (d.y j) := by
    apply mass_cost
    intro x
    simp only [u, d, differenceSource, difference, add_sub_cancel_right]
    rw [mul_assoc]
    exact drift_cost T a β β₀ _ x (fun i => hb i x) (fun i => hv.dy k i j x)
  have hz (j : I) : mass (u.z j) ≤ 2 * (3 * (C * L)) ^ 2 * mass r + 2 * mass (d.z j) := by
    apply mass_cost
    intro x
    simp only [u, d, differenceSource, difference, add_sub_cancel_right]
    rw [mul_assoc]
    exact drift_cost T a β β₀ _ x (fun i => hb i x) (fun i => hv.dz k i j x)
  have hy' := sum_le_sum (s := univ) (fun j _ => hy j)
  have hz' := sum_le_sum (s := univ) (fun j _ => hz j)
  simp only [sum_add_distrib, sum_const, card_univ, I, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, Nat.cast_ofNat] at hy' hz'
  change normSq u ≤ 558 * (C * L) ^ 2 * mass r + 2 * normSq d
  unfold normSq
  linarith only [hw, hy', hz']

/-- Fifteen products enter W and three enter each Y or Z component.
Young's inequality gives 2(15² + 6·3²) = 558 per tensor coordinate. -/
theorem differenceSource_cost (T : I → Equiv.Perm G) (a : ℝ)
    (c c₀ : Metric G) (β β₀ : Shift G) (v f g : Fin 10 → State G)
    (r : G → ℝ) {C L : ℝ}
    (hc : ∀ i j x, |c i j x - c₀ i j x| ≤ C * r x)
    (hb : ∀ i x, |β i x - β₀ i x| ≤ C * r x)
    (hv : ReferenceBounds T a v L) :
    (∑ k, normSq (differenceSource T a c c₀ β β₀ (v k) (f k) (g k))) ≤
      5580 * (C * L) ^ 2 * (∑ x, r x ^ 2) + 2 * ∑ k, normSq (difference (f k) (g k)) := by
  refine (sum_le_sum (fun k _ => component_cost T a c c₀ β β₀ v (f k) (g k) r hc hb hv k)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  unfold mass
  norm_num
  exact le_of_eq (by ring)

private theorem mass_difference_triangle (f g h : G → ℝ) :
    mass (fun x => f x - g x) ≤ 2 * mass (fun x => f x - h x) +
      2 * mass (fun x => g x - h x) := by
  unfold mass
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  nlinarith only [sq_nonneg (f x + g x - 2 * h x)]

theorem normSq_difference_triangle (f g h : State G) :
    normSq (difference f g) ≤ 2 * normSq (difference f h) + 2 * normSq (difference g h) := by
  have hw := mass_difference_triangle f.w g.w h.w
  have hy := sum_le_sum (s := univ) fun i _ => mass_difference_triangle (f.y i) (g.y i) (h.y i)
  have hz := sum_le_sum (s := univ) fun i _ => mass_difference_triangle (f.z i) (g.z i) (h.z i)
  simp only [sum_add_distrib, ← mul_sum] at hy hz
  simp only [normSq, difference]
  linarith only [hw, hy, hz]

/-- g₀ is the reference source evaluated by the same stencil. The actual
reference right-hand side g may also contain a consistency residual. -/
theorem differenceSource_residual_cost (T : I → Equiv.Perm G) (a : ℝ)
    (c c₀ : Metric G) (β β₀ : Shift G) (v f g g₀ : Fin 10 → State G)
    (r : G → ℝ) {C L : ℝ}
    (hc : ∀ i j x, |c i j x - c₀ i j x| ≤ C * r x)
    (hb : ∀ i x, |β i x - β₀ i x| ≤ C * r x)
    (hv : ReferenceBounds T a v L) :
    (∑ k, normSq (differenceSource T a c c₀ β β₀ (v k) (f k) (g k))) ≤
      5580 * (C * L) ^ 2 * (∑ x, r x ^ 2) +
      4 * (∑ k, normSq (difference (f k) (g₀ k))) +
      4 * (∑ k, normSq (difference (g k) (g₀ k))) := by
  have H := sum_le_sum (s := univ) fun k _ => normSq_difference_triangle (f k) (g k) (g₀ k)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at H
  linarith only [differenceSource_cost T a c c₀ β β₀ v f g r hc hb hv, H]

#print axioms differenceSource_cost
#print axioms normSq_difference_triangle
#print axioms differenceSource_residual_cost
end Repair.JetVariation
