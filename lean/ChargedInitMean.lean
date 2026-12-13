import ChargedInitSine

/-! Exact mean-square error coefficient on the sine slice. The finite
sum uses shift bijectivity and the two signed evaluations on the torus. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Filter Finset Real
open scoped Topology Real
set_option maxHeartbeats 1500000

theorem cosine_square_sum (n : ℕ) (hn : 2 ≤ n) :
    (∑ x : Grid n, cos (location n x 0)^2) = (Fintype.card (Grid n) : ℝ) / 2 := by
  let c (x : Grid n) := cos (location n x 0)^2
  have P : FieldPeriodic (fun z : SpaceTime => cos (z.2 0)) := by
    intro t x y h
    obtain ⟨k,hk⟩ := h 0
    simp only [hk, ← zsmul_eq_mul,cos_periodic.zsmul k (y 0)]
  have step (x : Grid n) : c (moves n 0 x) + c ((moves n 0).symm x) =
      2*c x + 2*sin (spacing n)^2*(1 - 2*c x) := by
    obtain ⟨F,B⟩ := signed_sites P n 0 0 x
    simp [direction] at F B
    unfold c
    rw [← F, ← B]
    simp only [cos_add,sin_neg,cos_neg]
    linear_combination 2 * cos (location n x 0)^2 * sin_sq_add_cos_sq (spacing n)
      + 2 * sin (spacing n)^2 * sin_sq_add_cos_sq (location n x 0)
  have S := sum_congr (s₁:=univ) rfl (fun x _ => step x)
  rw [sum_add_distrib,Equiv.sum_comp (moves n 0) c,Equiv.sum_comp (moves n 0).symm c,
    sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    ← mul_sum] at S
  have hs : 0 < spacing n := Repair.ProductWords.step_pos _
  have hl : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n+1 by omega)
  have hm := mul_le_mul_of_nonneg_left hl hs.le
  rw [spacing_period] at hm
  have hp := sin_pos_of_pos_of_lt_pi hs (by linarith [pi_pos])
  have Z : 2*sin (spacing n)^2 * ((Fintype.card (Grid n) : ℝ) - 2 * ∑ x, c x) = 0 := by
    linarith only [S]
  have H := (mul_eq_zero.mp Z).resolve_left (by positivity)
  change (∑ x, c x) = _
  linarith only [H]

theorem sine_mean_exact (κ e μ : ℝ) (he : e≠0) (n : ℕ) (hn : 2 ≤ n) :
    let b := sineData.fields κ e μ
    let d := initialGrid e b n - samplePhase b n 0
    defectSq (moves n) (spacing n) d / Fintype.card (Grid n) =
      ‖J (moves n) (spacing n) 0 d‖^2 / 2 := by
  intro b d
  have eq (x : Grid n) : ‖J (moves n) (spacing n) x d‖^2 =
      ‖J (moves n) (spacing n) 0 d‖^2 * cos (location n x 0)^2 := by
    unfold d b initialGrid
    rw [unit_correction_norm _ _ _ rfl,unit_correction_norm _ _ _ rfl,
      sine_rawGauss κ e μ he,sine_rawGauss κ e μ he,sq_abs,sq_abs]
    have loc : location n 0 0=0 := by simp [location]
    rw [loc,cos_zero]
    ring
  change (∑ x, ‖J (moves n) (spacing n) x d‖^2) / Fintype.card (Grid n) = _
  rw [sum_congr rfl (fun x _ => eq x)]
  rw [← mul_sum,cosine_square_sum n hn]
  have hcard : (0:ℝ) < Fintype.card (Grid n) := by positivity
  field_simp

theorem sine_mean_ratio (κ e μ : ℝ) (he : e≠0) :
    Tendsto (fun n => defectSq (moves n) (spacing n) (initialGrid e (sineData.fields κ e μ) n -
      samplePhase (sineData.fields κ e μ) n 0) / Fintype.card (Grid n) / spacing n^4)
      atTop (𝓝 (1/(1152*e^2) : ℝ)) := by
  have L := ((sine_correction_ratio κ e μ he).pow 2).div_const 2
  rw [show (1/(24*|e|))^2/2 = 1/(1152*e^2) by rw [div_pow,mul_pow,sq_abs]; ring] at L
  apply L.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [sine_mean_exact κ e μ he n hn]
  ring

#print axioms cosine_square_sum
#print axioms sine_mean_ratio
end EMKG.Full.Geometry.Charged
