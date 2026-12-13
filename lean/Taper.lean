import FieldLoss
import Window

/-! A single concrete cutoff on the three-torus. A multiplier on a
Parseval realization gives a Window at any order. Its moment test follows
from a Sobolev cap one order higher. -/
noncomputable section
namespace EMKG.Uniform
open TimeRef Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def taper (m : ℕ) (n : Freq) := max 0 (min 1 (2 - ‖n‖ / m))

variable {m s : ℕ}

theorem taper_range (m : ℕ) (n : Freq) : taper m n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem taper_even (m : ℕ) (n : Freq) : taper m (-n) = taper m n := by simp [taper]

theorem taper_low (hm : 0 < (m:ℝ)) (n : Freq) (hn : ‖n‖ ≤ m) : taper m n = 1 := by
  have h : ‖n‖ / m ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using hn)
  rw [taper,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem taper_high (hm : 0 < (m:ℝ)) (n : Freq) (hn : 2*m ≤ ‖n‖) : taper m n = 0 := by
  have h : 2 ≤ ‖n‖ / m := (le_div_iff₀ hm).mpr hn
  rw [taper,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]

private theorem clip (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a-b| := by
  rw [abs_le]
  have h := le_abs_self (a-b)
  have g := neg_le_abs (a-b)
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

theorem taper_lip (m : ℕ) (n p : Freq) :
    |taper m n - taper m p| ≤ ‖n-p‖/m := by
  refine (clip _ _).trans ?_
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ m by positivity)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [abs_sub_comm]
  exact abs_norm_sub_norm_le n p

variable {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {o : X →ₗ[ℝ] Freq → H}

def Parseval.window (iso : Parseval s o) (hm : 0 < (m:ℝ)) (J : X →ₗ[ℝ] X)
    (diag : ∀ v n, o (J v) n = taper m n • o v n) : Window X m where
  ι := Freq
  q n := ‖n‖
  χ := taper m
  energy v n := (wt s n * ‖o v n‖)^2
  op := J
  pos _ _ := sq_nonneg _
  cap := taper_range m
  low := taper_low hm
  residual v := by
    rw [← (iso (J v-v)).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [map_sub,Pi.sub_apply,diag,show taper m n • o v n - o v n = (taper m n - 1) • o v n by rw [sub_smul,one_smul],norm_smul,
      Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (taper_range m n).2)]
    ring

theorem Parseval.taper_moment (iso : Parseval s o) (hm : 0 < (m:ℝ)) (J : X →ₗ[ℝ] X)
    (diag : ∀ v n, o (J v) n = taper m n • o v n) {v : X} {b : ℝ}
    (high : SpectralCap (s+1) (o v) b) : (iso.window hm J diag).Moment b v := by
  let f (n : Freq) := ‖n‖^2 * (wt s n * ‖o v n‖)^2
  have finite (Ω : Finset Freq) : ∑ n ∈ Ω, f n ≤ b^2 := by
    refine le_trans (sum_le_sum ?_) (high Ω)
    intro n _
    unfold f wt
    rw [← mul_pow,pow_succ]
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [← mul_assoc,mul_comm ‖n‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (by positivity)) (norm_nonneg _)
  have hs : Summable f := summable_of_sum_le (fun n => by unfold f; positivity) finite
  exact ⟨hs,hs.tsum_le_of_sum_le finite⟩

theorem Parseval.taper_contract (iso : Parseval s o) (J : X →ₗ[ℝ] X)
    (diag : ∀ v n, o (J v) n = taper m n • o v n) (v : X) : ‖J v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine hasSum_le (fun n => ?_) (iso (J v)) (iso v)
  rw [diag,norm_smul,Real.norm_eq_abs,abs_of_nonneg (taper_range m n).1]
  exact pow_le_pow_left₀ (mul_nonneg (wt_pos s n).le (mul_nonneg (taper_range m n).1 (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (taper_range m n).2)
      (wt_pos s n).le) 2

#print axioms taper_range
#print axioms taper_even
#print axioms taper_low
#print axioms taper_high
#print axioms taper_lip
#print axioms Parseval.window
#print axioms Parseval.taper_moment
#print axioms Parseval.taper_contract
end EMKG.Uniform
