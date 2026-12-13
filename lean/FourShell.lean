import UCBase
noncomputable section
namespace EMKG.Full.Length
open EMKG.Uniform EMKG.Uniform.Torus Series PositiveStep CoupledSymbol
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

private theorem split_power : Summable (fun n : ℤ => ((1+‖n‖)^((4:ℝ)/3))⁻¹) := by
  have hp := (Real.summable_nat_rpow_inv.mpr (show (1:ℝ)<4/3 by norm_num)).comp_injective
    Nat.succ_injective
  apply Summable.of_nat_of_neg
  · simpa only [Function.comp_def,Int.norm_natCast,Nat.cast_succ,add_comm (1:ℝ)] using hp
  · simpa only [Function.comp_def,norm_neg,Int.norm_natCast,Nat.cast_succ,add_comm (1:ℝ)] using hp

/-- At the endpoint the remaining weight is precisely square summable.
Split the fourth inverse power into three one-dimensional p-series. -/
theorem inverse_four : Summable (fun d : Freq => ((1+‖d‖)⁻¹)^4) := by
  let g := fun n : ℤ => ((1+‖n‖)^((4:ℝ)/3))⁻¹
  have pos : 0 ≤ g := fun n => by unfold g; positivity
  have tri := split_power.mul_of_nonneg (split_power.mul_of_nonneg split_power pos pos)
    pos (fun _ => mul_nonneg (pos _) (pos _))
  let p := fun d : Freq => (d 0,d 1,d 2)
  have inj : Function.Injective p := by
    intro d e h
    simp only [p,Prod.mk.injEq] at h
    funext j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (tri.comp_injective inj)
  intro d
  change _ ≤ g (d 0) * (g (d 1) * g (d 2))
  let u := ((1+‖d‖)^((4:ℝ)/3))⁻¹
  have one (j : Fin 3) : u ≤ g (d j) :=
    inv_anti₀ (by positivity)
      (Real.rpow_le_rpow (by positivity) (add_le_add_right (norm_le_pi_norm d j) 1) (by norm_num))
  have hh : 0 ≤ u := by unfold u; positivity
  have idn : ((1+‖d‖)⁻¹)^4 = u * (u*u) := by
    rw [show u*(u*u) = u^3 by ring]
    unfold u
    rw [inv_pow,inv_pow,← Real.rpow_mul_natCast (by positivity),
      show (4:ℝ)/3*(↑(3:ℕ)) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  rw [idn]
  exact mul_le_mul (one 0) (mul_le_mul (one 1) (one 2) hh (pos _)) (mul_nonneg hh hh) (pos _)

open Projection
theorem fourth_budget (s : ℕ) (hs : 4 ≤ s) (j : ℕ) (hj : j ≤ 4) (m : ℕ) (f : Band m → ℝ)
    {B : ℝ} (hb : 0 ≤ B)
    (budget : (∑ i, (wt (s+2) (mode m i)*f i)^2) ≤ B^2) :
    (∑ i, wt j (mode m i)*f i) ≤ Real.sqrt (∑' d : Freq, ((1+‖d‖)⁻¹)^4) * B := by
  have tpos : 0 ≤ ∑' d : Freq, ((1+‖d‖)⁻¹)^4 := tsum_nonneg fun _ => by positivity
  have loss (d : Freq) : (wt j d / wt (s+2) d)^2 ≤ ((1+‖d‖)⁻¹)^4 := by
    have pos : 0 < 1+‖d‖ := by positivity
    have p : wt j d / wt (s+2) d ≤ ((1+‖d‖)⁻¹)^2 := by
      unfold wt
      refine le_trans (div_le_div_of_nonneg_left (pow_nonneg pos.le _)
        (pow_pos pos (j+2)) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg d))
          (Nat.add_le_add_right (hj.trans hs) 2))) ?_
      rw [pow_add]
      exact le_of_eq (by field_simp)
    rw [show ((1+‖d‖)⁻¹)^4 = (((1+‖d‖)⁻¹)^2)^2 by ring]
    exact pow_le_pow_left₀ (by unfold wt; positivity) p 2
  have H : (∑ i, (wt j (mode m i) / wt (s+2) (mode m i))^2) ≤
      ∑' d : Freq, ((1+‖d‖)⁻¹)^4 := by
    refine (Finset.sum_le_sum fun i _ => loss (mode m i)).trans ?_
    have h := inverse_four.sum_le_tsum (Finset.univ.image (mode m)) (fun _ _ => by positivity)
    rwa [Finset.sum_image (mode_inj m).injOn] at h
  have eq (i : Band m) : wt j (mode m i)*f i =
      (wt j (mode m i)/wt (s+2) (mode m i)) * (wt (s+2) (mode m i)*f i) := by
    have wpos : 0 < wt (s+2) (mode m i) := by unfold wt; positivity
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt tpos]
  simp_rw [eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
    (mul_le_mul H budget (Finset.sum_nonneg fun _ _ => sq_nonneg _) tpos)

#print axioms inverse_four
#print axioms fourth_budget
end EMKG.Full.Length
