import TimeDefect
import TimeLocal

/-! The velocity is compared at the center of the physical time cell.
This bound applies to each cutoff with the same constants. -/
noncomputable section
namespace EMKG.TimeRef
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem step_defect {F : E → E} {y v : ℝ → E} {t k A B : ℝ}
    (hk : 0 < k) (hA : 0 ≤ A)
    (hv : ∀ s ∈ Icc t (t+k), HasDerivAt y (v s) s)
    (hreg : ∀ s ∈ Icc t (t+k), ContDiffAt ℝ 2 v s ∧ ‖deriv (deriv v) s‖ ≤ A)
    (hsp : ‖F (avg (y t) (y (t+k))) - v (t+k/2)‖ ≤ B*k^2) :
    ‖F (avg (y t) (y (t+k))) - k⁻¹ • (y (t+k)-y t)‖ ≤ (B+A)*k^2 := by
  have left : t+k/2-k/2 = t := by ring
  have right : t+k/2+k/2 = t+k := by ring
  have sec := secant_of_second (t:=t+k/2) (y:=y) (v:=v) hk hA
    (by rw [left,right]; exact hv) (by rw [left,right]; exact hreg)
  rw [left,right,norm_sub_rev] at sec
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v (t+k/2)) _).trans
    (add_le_add hsp (sec.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (half_le_self hk.le) 2) hA)))

#print axioms step_defect
end EMKG.TimeRef
