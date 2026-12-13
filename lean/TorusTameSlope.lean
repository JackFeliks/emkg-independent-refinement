import TorusTameProduct

/-! A mean-value bound for the grid norm, without a dimension factor or
a choice of times varying by site in the mean-square estimate. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter
open scoped ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m k p q : ℕ} {B C D : ℝ} {a : Grid n → E →L[ℝ] F} {u : Grid n → E}
namespace Tame


theorem Size.increment {f d : ℝ → Grid n → E}
    (h : ∀ t, HasDerivAt f (d t) t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, Size n m p B C (d t)) :
    Size n m p B C (f 1 - f 0) := by
  let v := f 1 - f 0
  choose L normL hL using (fun x => exists_dual_vector'' ℝ (v x))
  let a := fun g : Grid n → E => mean n (fun x => ‖v x‖ * L x (g x))
  have da (t) : HasDerivAt (fun r => a (f r)) (a (d t)) t := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => ?_)
    exact HasDerivAt.const_mul _ ((L x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (h t) x))
  obtain ⟨c,hc,hval⟩ := exists_hasDerivAt_eq_slope (fun r => a (f r)) (fun r => a (d r))
    zero_lt_one (fun t _ => (da t).continuousAt.continuousWithinAt) (fun t _ => da t)
  have he : a (d c) = mass n v := by
    simp only [sub_zero,div_one] at hval
    rw [hval]
    unfold a mass mean
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have D : L x (f 1 x - f 0 x) = ‖v x‖ := hL x
    rw [← mul_sub,← map_sub,D,← sq]
  constructor
  · have pt (x) : 2 * (‖v x‖ * L x (d c x)) ≤ ‖v x‖^2 + ‖d c x‖^2 := by
      have U : L x (d c x) ≤ ‖d c x‖ :=
        (le_abs_self _).trans (((L x).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (normL x)))
      have X := mul_le_mul_of_nonneg_left U (norm_nonneg (v x))
      linarith only [X,sq_nonneg (‖v x‖-‖d c x‖)]
    have I := mean_le pt
    rw [mean_smul,mean_plus] at I
    change 2 * a (d c) ≤ mass n v + mass n (d c) at I
    change mass n v ≤ C * B
    linarith only [he,I,(b c (Ioo_subset_Icc_self hc)).avg]
  · intro l x
    have d1 (t : ℝ) : HasDerivAt (fun r => f r x) (d t x) t := hasDerivAt_pi.mp (h t) x
    have le (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖d t x‖ ≤ Real.sqrt C :=
      Real.le_sqrt_of_sq_le ((b t ht).low l x)
    have D := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (d1 t).hasDerivWithinAt) le (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    rw [sub_zero,norm_one,mul_one] at D
    exact (pow_le_pow_left₀ (norm_nonneg _) D 2).trans_eq
      (Real.sq_sqrt ((sq_nonneg _).trans ((b 0 (left_mem_Icc.mpr zero_le_one)).low l x)))

def interp (n : ℕ) (i : Axis) (u : Grid n → E) (t : ℝ) : Grid n → E :=
  (1-t) • u + t • (u ∘ moves n i)

theorem Control.interp_bound (h : Control n m k p B C u) (i : Axis)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Control n m k p B (4*C) (interp n i u t) := by
  intro w hw l
  rw [interp,jet_plus,jet_smul,jet_smul,jet_move]
  have H := h w hw l
  exact (H.times (r:=1-t) (by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith only [ht.1])).plus
    ((H.perm (moves n i)).times (r:=t) (by rw [abs_of_nonneg ht.1]; exact ht.2))

theorem interp_derivative (n : ℕ) (i : Axis) (u : Grid n → E) {f : E → F}
    (hf : ContDiff ℝ ∞ f) (w : List Axis) (t : ℝ) :
    HasDerivAt (fun r => jet n w ((spacing n)⁻¹ • (f ∘ interp n i u r)))
      (jet n w (fun x => fderiv ℝ f (interp n i u t x) (delta n i u x))) t := by
  apply jet_deriv
  apply hasDerivAt_pi.mpr
  intro x
  have H : HasDerivAt (fun r => interp n i u r x) (u (moves n i x) - u x) t := by
    have A := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).smul_const (u x)).add
      ((hasDerivAt_id' t).smul_const (u (moves n i x)))
    simp only [zero_sub,neg_smul,one_smul,neg_add_eq_sub] at A
    exact A
  have R := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t H
  rw [delta,map_smul]
  exact R.const_smul _

theorem jet_step (n : ℕ) (i : Axis) (w : List Axis) (f : E → F) (u : Grid n → E) :
    jet n (w++[i]) (f ∘ u) = jet n w ((spacing n)⁻¹ • (f ∘ interp n i u 1)) -
      jet n w ((spacing n)⁻¹ • (f ∘ interp n i u 0)) := by
  simp only [interp,sub_self,zero_smul,one_smul,zero_add,sub_zero,add_zero,jet_append,
    jet_cons,jet_nil,← jet_sub,← smul_sub]
  rfl

#print axioms Size.increment
#print axioms interp_derivative

end Tame
end EMKG.Full.Geometry.Charged.Jets.Torus
