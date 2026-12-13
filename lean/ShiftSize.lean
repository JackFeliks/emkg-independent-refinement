import NearFlatLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A coordinate shift of an actual filtered polynomial is represented on
the same band after losing one derivative, with the grid length as bound. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series Full.PositiveStep
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

theorem shift_size (b : Module.Basis α ℝ State) (s : ℕ) {m : ℕ} (w : SpaceN α m)
    (i : Axis) (h : ℝ) (hh : 0 < h) :
    ∃ v : SpaceN α m, ‖v‖ ≤ h*‖w‖ ∧ ∀ x,
      poly b s v x = poly b (s+1) w (x + h • (direction i).2) - poly b (s+1) w x := by
  classical
  let y := h • (direction i).2
  let c (d : Freq) := (phase y d - 1) * ((1+‖d‖ : ℝ)⁻¹ : ℝ)
  let v : SpaceN α m := WithLp.toLp 2 fun k => c (mode m k) • w k
  have bound (d : Freq) : ‖c d‖ ≤ h := by
    have arg : argument d y = (d i : ℝ) * h := by
      unfold argument y direction
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    have step : ‖phase y d - 1‖ ≤ ‖argument d y‖ := by
      simpa only [phase,mul_comm (Complex.I)] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=argument d y))
    rw [arg,norm_mul,Real.norm_eq_abs h,abs_of_pos hh] at step
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    calc
      _ ≤ ‖(d i : ℝ)‖ * h := step
      _ ≤ (1+‖d‖)*h := by
        have co : ‖(d i : ℝ)‖ = ‖d i‖ := by rw [Real.norm_eq_abs,Int.norm_eq_abs]
        rw [co]
        exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm d i).trans
          (le_add_of_nonneg_left zero_le_one)) hh.le
      _ = _ := mul_comm _ _
  refine ⟨v,?_,?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg hh.le (norm_nonneg _))
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    change ‖c (mode m k) • w k‖ ^2 ≤ _
    rw [norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound _) 2) (sq_nonneg _)
  · intro x
    have shift (d : Freq) : phase (x+y) d = phase x d * phase y d := by
      simp only [phase,argument,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,
        add_mul,Complex.exp_add]
    change poly b s v x = poly b (s+1) w (x+y) - poly b (s+1) w x
    simp only [← reconstruct_input,reconstruct,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_smul,← Complex.sub_re]
    congr 2
    simp only [four,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [v,c,PiLp.smul_apply,smul_eq_mul,shift,inputWeight,wt,
      pow_succ, mul_inv_rev,Complex.ofReal_mul,Complex.ofReal_inv]
    ring

#print axioms shift_size
end EMKG.Uniform.Torus.Family
