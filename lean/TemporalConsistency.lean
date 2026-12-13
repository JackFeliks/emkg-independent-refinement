import TimeDefect

/-! Temporal consistency for a projected smooth comparison path.
The map on the path is tested in a stronger space, so its Lipschitz
constant need not extend to pairs in the error norm. -/
noncomputable section
namespace EMKG.TimeRef
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxHeartbeats 1500000

/-- In the higher regularity norm, the two first derivatives in the
arithmetic mean cancel at the central time. -/
theorem mean_of_second {w : ℝ → E} {t k A : ℝ} (hk : 0 < k) (hA : 0 ≤ A)
    (reg : ∀ s ∈ Icc (t-k/2) (t+k/2), ContDiffAt ℝ 2 w s ∧ ‖deriv (deriv w) s‖ ≤ A) :
    ‖(1/2:ℝ) • (w (t-k/2) + w (t+k/2)) - w t‖ ≤ A*(k/2)^2 := by
  have ht : t ∈ Icc (t-k/2) (t+k/2) := ⟨by linarith only [hk],by linarith only [hk]⟩
  let R (s : ℝ) := w s - w t - (s-t) • deriv w t
  have hm : ‖R (t-k/2)‖ ≤ A*(k/2)^2 := by
    have b := first_order_remainder hA ht (left_mem_Icc.mpr (le_trans ht.1 ht.2)) reg
    rwa [show |t-k/2-t| = k/2 by rw [show t-k/2-t = -(k/2) by ring,abs_neg,
      abs_of_pos (half_pos hk)]] at b
  have hp : ‖R (t+k/2)‖ ≤ A*(k/2)^2 := by
    have b := first_order_remainder hA ht (right_mem_Icc.mpr (le_trans ht.1 ht.2)) reg
    rwa [show |t+k/2-t| = k/2 by rw [add_sub_cancel_left,abs_of_pos (half_pos hk)]] at b
  have eq : (1/2:ℝ) • (w (t-k/2) + w (t+k/2)) - w t =
      (1/2:ℝ) • (R (t-k/2) + R (t+k/2)) := by unfold R; module
  rw [eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [norm_add_le (R (t-k/2)) (R (t+k/2)), hm,hp]

/-- The spatial truncation residual is required only on the exact central
state. The stronger path w and its projection π are independent of any
numerical trajectory. m is the spectral cutoff, not the physical grid size. -/
def Consistency (F : E → E) (y : ℕ → E) (N : ℕ) (k A : ℝ) : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (π : Y →L[ℝ] E) (w : ℝ → Y) (m : ℕ),
    0 < m ∧ (m:ℝ)⁻¹ ≤ k^2 ∧
    (∀ i ≤ N, y i = π (w (i*k))) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 w s ∧ ‖deriv (deriv w) s‖ ≤ A) ∧
    (∀ s ∈ Icc (0:ℝ) (N*k), ContDiffAt ℝ 2 (π ∘ deriv w) s ∧
      ‖deriv (deriv (π ∘ deriv w)) s‖ ≤ A) ∧
    ∀ i < N, let t := (i:ℝ)*k+k/2
             let u := (1/2:ℝ) • (w (t-k/2) + w (t+k/2))
             ‖F (π (w t)) - π (deriv w t)‖ ≤ A/(m:ℝ) ∧
             ‖F (π u) - F (π (w t))‖ ≤ A*‖u - w t‖

theorem consistency_sharp {F : E → E} {y : ℕ → E} {N : ℕ} {k A : ℝ}
    (hk : 0 < k) (hA : 0 ≤ A) (d : Consistency F y N k A) (i : ℕ) (hi : i < N) :
    ‖F ((1/2:ℝ) • (y i + y (i+1))) - k⁻¹ • (y (i+1)-y i)‖ ≤
      (A+A^2)*(k/2)^2 + A*k^2 := by
  obtain ⟨Y,nY,sY,π,w,m,_,cut,nodes,reg,vel,localData⟩ := d
  let t := (i:ℝ)*k+k/2
  let u := (1/2:ℝ) • (w (t-k/2) + w (t+k/2))
  have hl : t-k/2 = (i:ℝ)*k := add_sub_cancel_right _ _
  have hr : t+k/2 = ((i+1:ℕ):ℝ)*k := by unfold t; rw [Nat.cast_succ]; ring
  have sub : Icc (t-k/2) (t+k/2) ⊆ Icc (0:ℝ) (N*k) := by
    rw [hl,hr]
    exact Icc_subset_Icc (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hk.le)
  have avg : ‖u - w t‖ ≤ A*(k/2)^2 := mean_of_second hk hA (fun x hx => reg x (sub hx))
  have der (s : ℝ) (hs : s ∈ Icc (t-k/2) (t+k/2)) :
      HasDerivAt (π ∘ w) ((π ∘ deriv w) s) s :=
    π.hasFDerivAt.comp_hasDerivAt s ((reg s (sub hs)).1.differentiableAt (by norm_num)).hasDerivAt
  have sec := secant_of_second hk hA der (fun s hs => vel s (sub hs))
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,hl,hr,
    ← nodes i hi.le,← nodes (i+1) hi] at sec
  have mid : (1/2:ℝ) • (y i + y (i+1)) = π u := by
    unfold u
    rw [hl,hr,map_smul,map_add,nodes i hi.le,nodes _ hi]
  obtain ⟨rs,lip⟩ := localData i hi
  have r : ‖F (π (w t)) - π (deriv w t)‖ ≤ A*k^2 :=
    rs.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left cut hA)
  have l : ‖F (π u) - F (π (w t))‖ ≤ A*(A*(k/2)^2) :=
    lip.trans (mul_le_mul_of_nonneg_left avg hA)
  rw [mid,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (π (deriv w t)) _).trans ?_
  rw [norm_sub_rev (π (deriv w t)) (F (π u))]
  refine (add_le_add sec ((norm_sub_le_norm_sub_add_norm_sub _ (F (π (w t))) _).trans
    (add_le_add l r))).trans_eq ?_
  ring

theorem consistency_bound {F : E → E} {y : ℕ → E} {N : ℕ} {k A : ℝ}
    (hk : 0 < k) (hA : 0 ≤ A) (d : Consistency F y N k A) (i : ℕ) (hi : i < N) :
    ‖F ((1/2:ℝ) • (y i + y (i+1))) - k⁻¹ • (y (i+1)-y i)‖ ≤ (A+A^2+A)*k^2 := by
  refine (consistency_sharp hk hA d i hi).trans ?_
  rw [add_mul (A+A^2) A]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (half_pos hk).le (half_le_self hk.le) 2) (by positivity)) _

#print axioms mean_of_second
#print axioms consistency_sharp
#print axioms consistency_bound
end EMKG.TimeRef
