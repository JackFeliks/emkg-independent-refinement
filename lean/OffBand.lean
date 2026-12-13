import Young

/-! A finite input may have infinitely many output frequencies after
multiplication by a variable coefficient. Control every output window
by the same Schur estimate and use Plancherel on the full product. -/
noncomputable section
namespace EMKG.Uniform
open Finset TimeRef
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {ι H Y : Type} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ H] [NormedSpace ℝ Y] in
/-- Every rectangular restriction has the same row and column bound.
The output vector itself need not have finite Fourier support. -/
theorem whole_schur (x : ι → Freq) (hx : Function.Injective x) (w : Freq → ℝ)
    (hw : ∀ n, 0 ≤ w n) {A : ℝ} (ha : 0 ≤ A) (limit : ∀ Ω : Finset Freq, ∑ n ∈ Ω, w n ≤ A)
    (z : Modes ι H) (f : Freq → H) (v : Y) (iso : HasSum (fun n => ‖f n‖^2) (‖v‖^2))
    (bound : ∀ n, ‖f n‖ ≤ ∑ j, w (n - x j) * ‖z j‖) : ‖v‖ ≤ A*‖z‖ := by
  classical
  have row (n : Freq) : (∑ j, w (n - x j)) ≤ A := by
    have inj : Function.Injective (fun j => n-x j) := fun _ _ h => hx (sub_right_injective h)
    simpa only [sum_image inj.injOn] using limit (univ.image (fun j => n-x j))
  have col (Ω : Finset Freq) (j : ι) : (∑ n ∈ Ω, w (n - x j)) ≤ A := by
    have inj : Function.Injective (fun n => n-x j) := fun _ _ h => sub_left_injective h
    simpa only [sum_image inj.injOn] using limit (Ω.image (fun n => n-x j))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,PiLp.norm_sq_eq_of_L2 _ z]
  refine le_of_tendsto' iso fun Ω => ?_
  refine le_trans (b:=∑ n ∈ Ω, A * ∑ j, w (n-x j) * ‖z j‖^2) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    have cs := weighted_cs (fun j => w (n-x j)) (fun j => ‖z j‖) (fun _ => hw _)
    exact ((pow_le_pow_left₀ (norm_nonneg _) (bound n) 2).trans cs).trans
      (mul_le_mul_of_nonneg_right (row n) (sum_nonneg fun _ _ =>
        mul_nonneg (hw _) (sq_nonneg _)))
  rw [← mul_sum,sum_comm,sq A,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (col Ω j) (sq_nonneg _)

/-- The coefficient bound, its filtered version and the commutator
estimate all hold in the ambient space. The cutoff Lipschitz bound is
in the actual lattice coordinates. -/
theorem off_band (x : ι → Freq) (E : Modes ι H →L[ℝ] Y) (P : Y →L[ℝ] Modes ι H)
    (J : Modes ι H →L[ℝ] Modes ι H) (S : Y →L[ℝ] Y) (out : Y →ₗ[ℝ] Freq → H)
    (χ : Freq → ℝ) (M : Freq → H →L[ℝ] H) {s : ℕ} {m C A : ℝ}
    (hs : 4 ≤ s) (hm : 0 < m) (hc : 1 ≤ C) (ha : 0 ≤ A) (mom : Moment C)
    (hx : Function.Injective x) (cap : ∀ n, |χ n| ≤ 1) (lip : ∀ n p, |χ n - χ p| ≤ ‖n-p‖/m)
    (iso : ∀ v, HasSum (fun n => ‖out v n‖^2) (‖v‖^2))
    (diag : ∀ v n, out (E (J (P v))) n = χ n • out v n)
    (cut : ∀ z j, J z j = χ (x j) • z j)
    (conv : ∀ z n, out (S (E z)) n = ∑ j, M (n-x j) (z j))
    (budget : ∀ Ω, Budget s Ω (fun n => ‖M n‖) A) (z : Modes ι H) :
    ‖E (J (P (S (E z)))) - S (E (J z))‖ ≤ C*A/m*‖z‖ ∧
    ‖E (J (P (S (E z))))‖ ≤ C*A*‖z‖ ∧ ‖S (E z)‖ ≤ C*A*‖z‖ := by
  have cp : 0 ≤ C := zero_le_one.trans hc
  have lim (Ω : Finset Freq) := mom s hs Ω (fun n => ‖M n‖) A ha (budget Ω)
  have f0 (Ω : Finset Freq) : (∑ n ∈ Ω, ‖M n‖) ≤ C*A := by
    exact (sum_le_sum fun n _ => le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (norm_nonneg n))).trans (lim Ω)
  have f1 (Ω : Finset Freq) : (∑ n ∈ Ω, ‖n‖/m*‖M n‖) ≤ C*A/m := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right ((sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans
        (lim Ω)) hm.le
  have raw (n : Freq) : ‖out (S (E z)) n‖ ≤ ∑ j, ‖M (n-x j)‖*‖z j‖ := by
    rw [conv]
    exact norm_sum_le_of_le _ (fun j _ => (M (n-x j)).le_opNorm _)
  refine ⟨?_,?_,whole_schur x hx (fun n => ‖M n‖) (fun _ => norm_nonneg _)
      (by positivity) f0 z _ _ (iso _) raw⟩
  · refine whole_schur x hx (fun n => ‖n‖/m*‖M n‖) (fun _ => by positivity)
      (by positivity) f1 z _ _ (iso _) ?_
    intro n
    rw [map_sub,Pi.sub_apply,diag,conv,conv,Finset.smul_sum,← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [cut,map_smul,← sub_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (lip _ _) ((M (n-x j)).le_opNorm _) (norm_nonneg _) (by positivity)
  · refine whole_schur x hx (fun n => ‖M n‖) (fun _ => norm_nonneg _)
      (by positivity) f0 z _ _ (iso _) ?_
    intro n
    rw [diag,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cap n)).trans (raw n)

#print axioms whole_schur
#print axioms off_band
end EMKG.Uniform
