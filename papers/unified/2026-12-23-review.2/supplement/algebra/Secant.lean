import Mathlib

/- Finite-dimensional witness lemmas for the enclosure experiment.
   No assertion about a floating-point program is assumed as a theorem. -/
noncomputable section
namespace Midpoint
open Matrix
variable {ι : Type} [Fintype ι]

theorem diagonal_obstruction (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (u : ι → ℝ) (active : ∃ i, 0 < u i) (a : ℝ)
    (sub : ∀ i, a * u i ≤ ∑ j, B i j * u j)
    (w : ι → ℝ) (pos : ∀ i, 0 < w i) :
    ∃ i, a * w i ≤ ∑ j, B i j * w j := by
  classical
  obtain ⟨j,hj⟩ := active
  haveI : Nonempty ι := ⟨j⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun l => u l / w l) Finset.univ_nonempty
  have hu : 0 < u i := by
    have d := lt_of_lt_of_le (div_pos hj (pos j)) (hi j (Finset.mem_univ _))
    simpa using (lt_div_iff₀ (pos i)).mp d
  have rat (l : ι) : u l * w i ≤ u i * w l :=
    (div_le_div_iff₀ (pos l) (pos i)).mp (hi l (Finset.mem_univ _))
  refine ⟨i, le_of_mul_le_mul_right ?_ hu⟩
  calc
    a * w i * u i = a * u i * w i := by ring
    _ ≤ (∑ j, B i j * u j) * w i := mul_le_mul_of_nonneg_right (sub i) (pos i).le
    _ ≤ (∑ j, B i j * w j) * u i := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => by
        simpa [mul_assoc, mul_comm (w l) (u i)] using mul_le_mul_of_nonneg_left (rat l) (hB i l)

theorem weighted_exclusion (C : Matrix ι ι ℝ) (hC : ∀ i j, 0 ≤ C i j)
    (d w : ι → ℝ) (pos : ∀ i, 0 < w i)
    (strict : ∀ i, (∑ j, C i j * w j) < w i)
    (bound : ∀ i, |d i| ≤ ∑ j, C i j * |d j|) : d = 0 := by
  funext i
  change d i = 0
  by_contra hn
  obtain ⟨l,hl⟩ := diagonal_obstruction C hC (fun j => |d j|)
    ⟨i,abs_pos.mpr hn⟩ 1 (by simpa using bound) w pos
  exact (not_lt.mpr (by simpa using hl)) (strict l)

theorem secant_exclusion [DecidableEq ι] (A G C : Matrix ι ι ℝ) (d w : ι → ℝ)
    (pos : ∀ i, 0 < w i) (secant : G *ᵥ d = d)
    (cover : ∀ i j, |(1 - A + A * G) i j| ≤ C i j)
    (strict : ∀ i, (∑ j, C i j * w j) < w i) : d = 0 := by
  apply weighted_exclusion C (fun i j => le_trans (abs_nonneg _) (cover i j)) d w pos strict
  have eq : (1 - A + A * G) *ᵥ d = d := by
    rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, secant, sub_add_cancel]
  intro i
  calc
    |d i| = |((1 - A + A * G) *ᵥ d) i| := by rw [eq]
    _ ≤ ∑ j, |(1 - A + A * G) i j * d j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C i j * |d j| := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (cover i j) (abs_nonneg _)

#print axioms diagonal_obstruction
#print axioms weighted_exclusion
#print axioms secant_exclusion
end Midpoint
