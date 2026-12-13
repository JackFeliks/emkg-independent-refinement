import Mixed

/-! Full-lattice nonlinear estimates. Restrict every input to the same
finite window. Any fixed output window is eventually contained there.
The uniform bounds pass through the limit of the actual Fourier sums. -/
noncomputable section
namespace EMKG.Uniform
open Finset Filter
open scoped Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {H Y Z : Type} [NormedAddCommGroup H] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  {s t : ℕ} {C A B : ℝ}

theorem mixed_limit (m : Moment C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : 4 ≤ s) (ht : 4 ≤ t) (f : Freq → H) (g : Freq → Y)
    (term : Freq → Freq → Z) (conv : Freq → Z)
    (af : ∀ Ω, Budget s Ω (fun n => ‖f n‖) A)
    (bg : ∀ Ω, Budget t Ω (fun n => ‖g n‖) B)
    (ker : Freq → Freq → ℝ)
    (dom : ∀ n j, wt s n * ‖term n j‖ ≤ ker n j * (‖f (n-j)‖ * ‖g j‖))
    (bound : ∀ n j, ker n j ≤ ((s:ℝ)+1)*2^s *
       ((1+‖n-j‖)*wt t j+wt s (n-j)*(1+‖j‖)))
    (rep : ∀ n, HasSum (term n) (conv n)) (Ω : Finset Freq) :
    Budget s Ω (fun n => ‖conv n‖) (gain C s * A * B) := by
  classical
  let h (I : Finset Freq) (n : Freq) := wt s n * ‖∑ j ∈ I, term n j‖
  have lim : Tendsto (fun I => ∑ n ∈ Ω, (h I n)^2) atTop
      (𝓝 (∑ n ∈ Ω, (wt s n * ‖conv n‖)^2)) := by
    refine tendsto_finsetSum Ω fun n _ => ?_
    exact (tendsto_const_nhds.mul (rep n).norm).pow 2
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop Ω] with I hI
  refine le_trans (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)) ?_
  let x : I → Freq := Subtype.val
  let Δ := (I ×ˢ I).image (fun p => p.1-p.2)
  have covers (i j : I) : x i-x j ∈ Δ :=
    mem_image.mpr ⟨(i.val,j.val),mem_product.mpr ⟨i.property,j.property⟩,rfl⟩
  have size : Size t x (fun j => ‖g (x j)‖) B := by
    unfold Size x
    rw [sum_coe_sort I (fun n => (wt t n * ‖g n‖)^2)]
    exact bg I
  have test (i : I) : h I (x i) ≤
      ∑ j : I, ker (x i) (x j) * (‖f (x i-x j)‖ * ‖g (x j)‖) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le I (term (x i)))
      (show 0 ≤ wt s (x i) by unfold wt; positivity)).trans ?_
    rw [mul_sum,← sum_coe_sort I (fun j => wt s (x i) * ‖term (x i) j‖)]
    exact sum_le_sum fun j _ => dom _ _
  rw [← sum_coe_sort I (fun n => (h I n)^2)]
  exact mixed m ha hb hs ht x Subtype.val_injective Δ covers (fun n => ‖f n‖)
    (fun j => ‖g (x j)‖) (fun i => h I (x i)) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (fun _ => by unfold h wt; positivity)
    (af Δ) size (fun i j => ker (x i) (x j)) test (fun i j => bound _ _)

theorem algebra (m : Moment C) (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : 4 ≤ s)
    (f : Freq → H) (g : Freq → Y) (term : Freq → Freq → Z) (conv : Freq → Z)
    (af : ∀ Ω, Budget s Ω (fun n => ‖f n‖) A)
    (bg : ∀ Ω, Budget s Ω (fun n => ‖g n‖) B)
    (dom : ∀ n j, ‖term n j‖ ≤ ‖f (n-j)‖ * ‖g j‖)
    (rep : ∀ n, HasSum (term n) (conv n)) (Ω : Finset Freq) :
    Budget s Ω (fun n => ‖conv n‖) (gain C s * A * B) := by
  exact mixed_limit m ha hb hs hs f g term conv af bg (fun n _ => wt s n)
    (fun n j => mul_le_mul_of_nonneg_left (dom n j) (by unfold wt; positivity))
    (prod_weight s) rep Ω

/-- Absolute convergence on the entire lattice. One derivative on
the second factor is allowed. -/
theorem product_summable [CompleteSpace Z] (m : Moment C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : 4 ≤ s) (ht : 4 ≤ t) (f : Freq → H) (g : Freq → Y) (term : Freq → Freq → Z)
    (af : ∀ Ω, Budget s Ω (fun n => ‖f n‖) A)
    (bg : ∀ Ω, Budget t Ω (fun n => ‖g n‖) B)
    (dom : ∀ n j, ‖term n j‖ ≤ ‖f (n-j)‖ * ((1+‖j‖)*‖g j‖)) (n : Freq) :
    Summable (term n) := by
  have fmax (d : Freq) : ‖f d‖ ≤ C*A := by
    refine (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg d))).trans ?_
    simpa only [sum_singleton] using m s hs {d} _ A ha (af {d})
  have sum : Summable (fun j => (1+‖j‖)*‖g j‖) :=
    summable_of_sum_le (fun _ => by positivity) (fun Ω => m t ht Ω _ B hb (bg Ω))
  exact Summable.of_norm_bounded (sum.mul_left (C*A)) fun j =>
    (dom n j).trans (mul_le_mul_of_nonneg_right (fmax _) (by positivity))

theorem bilinear_algebra [CompleteSpace Z] [NormedSpace ℝ H] [NormedSpace ℝ Y]
    [NormedSpace ℝ Z] (m : Moment C) (ha : 0 ≤ A) (hb : 0 ≤ B) (hs : 4 ≤ s)
    (f : Freq → H) (g : Freq → Y) (L : H →L[ℝ] Y →L[ℝ] Z) (hL : ‖L‖ ≤ 1)
    (af : ∀ Ω, Budget s Ω (fun n => ‖f n‖) A)
    (bg : ∀ Ω, Budget s Ω (fun n => ‖g n‖) B) :
    (∀ n, Summable (fun j => L (f (n-j)) (g j))) ∧
    ∀ Ω, Budget s Ω (fun n => ‖∑' j, L (f (n-j)) (g j)‖) (gain C s * A * B) := by
  let term (n j : Freq) := L (f (n-j)) (g j)
  have dom (n j : Freq) : ‖term n j‖ ≤ ‖f (n-j)‖*‖g j‖ := by
    refine ((L (f (n-j))).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)) (norm_nonneg _)
  have sum := product_summable m ha hb hs hs f g term af bg fun n j =>
    (dom n j).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))
      (norm_nonneg _))
  exact ⟨sum,algebra m ha hb hs f g term (fun n => ∑' j, term n j) af bg dom
    (fun n => (sum n).hasSum)⟩

#print axioms mixed_limit
#print axioms algebra
#print axioms product_summable
#print axioms bilinear_algebra
end EMKG.Uniform
