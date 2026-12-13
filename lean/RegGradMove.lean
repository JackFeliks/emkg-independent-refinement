import RegGradBase

/-! Move an entire rectangle along an affine path. Its differential
separates the base, short side and error. The base displacement pairs
with a mixed increment of the derivative. This avoids dividing the
error by the spatial step. -/
noncomputable section
namespace EMKG.Full.Selector.Rect
open Set
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {L : ℝ}

def step (f : E → F) (q d z a b c : E) :=
  diff (fderiv ℝ f) q d z a +
    (fderiv ℝ f (q+d+z) - fderiv ℝ f (q+d)) b +
    (fderiv ℝ f (q+d+z) - fderiv ℝ f (q+z)) c

theorem step_deriv {q d z : ℝ → E} {a b c : E} {t : ℝ}
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (B : Box S (q t) (d t) (z t))
    (hq : HasDerivAt q a t) (hd : HasDerivAt d b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => diff f (q s) (d s) (z s))
      (step f (q t) (d t) (z t) a b c) t := by
  have H := ((((hf _ B.all).hasFDerivAt.comp_hasDerivAt t ((hq.fun_add hd).fun_add hz)).fun_sub
       ((hf _ B.qz).hasFDerivAt.comp_hasDerivAt t (hq.fun_add hz))).fun_sub
       ((hf _ B.qd).hasFDerivAt.comp_hasDerivAt t (hq.fun_add hd))).fun_add
       ((hf _ B.q0).hasFDerivAt.comp_hasDerivAt t hq)
  convert H using 1
  · rfl
  simp only [step,diff,add_apply,sub_apply,map_add]
  abel

theorem step_estimate {q d z a b c : E} {K : ℝ}
    (hl : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L*‖x-y‖)
    (B : Box S q d z) (hm : ‖diff (fderiv ℝ f) q d z‖ ≤ K*‖d‖*‖z‖) :
    ‖step f q d z a b c‖ ≤ K*‖d‖*‖z‖*‖a‖ + L*‖z‖*‖b‖ + L*‖d‖*‖c‖ := by
  have A := hl _ B.all _ B.qd
  have D := hl _ B.all _ B.qz
  rw [add_sub_cancel_left] at A
  rw [add_sub_add_right_eq_sub,add_sub_cancel_left] at D
  unfold step
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.le_opNorm _ a).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
    ((ContinuousLinearMap.le_opNorm _ b).trans (mul_le_mul_of_nonneg_right A (norm_nonneg _)))))
    ((ContinuousLinearMap.le_opNorm _ c).trans (mul_le_mul_of_nonneg_right D (norm_nonneg _))))

theorem moving {q d z q' d' z' : E} {K C h : ℝ}
    (hv : Convex ℝ S) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hl : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L*‖x-y‖)
    (hm : ∀ x y w, Box S x y w → ‖diff (fderiv ℝ f) x y w‖ ≤ K*‖y‖*‖w‖)
    (B : Box S q d z) (B' : Box S q' d' z')
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hd : ‖d‖ ≤ C*h) (hd' : ‖d'‖ ≤ C*h) (hq : ‖q'-q‖ ≤ C*h)
    (hdif : ‖d'-d‖ ≤ C*h^2) :
    ‖diff f q' d' z' - diff f q d z‖ ≤
      (K*C^2 + L*C)*h*(‖z'-z‖ + h*(‖z'‖ + ‖z‖)) := by
  let g (t : ℝ) := diff f (line q q' t) (line d d' t) (line z z' t)
  let D (t : ℝ) := step f (line q q' t) (line d d' t) (line z z' t)
    (q'-q) (d'-d) (z'-z)
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (D t) t :=
    step_deriv hf (line_box hv B B' ht) (line_deriv q q' t) (line_deriv d d' t) (line_deriv z z' t)
  have bd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖D t‖ ≤ (K*C^2 + L*C)*h*(‖z'-z‖ + h*(‖z'‖ + ‖z‖)) := by
    have H := line_box hv B B' ht
    have dd := line_bound ht hd hd'
    have zz : ‖line z z' t‖ ≤ ‖z'‖ + ‖z‖ :=
      line_bound ht (le_add_of_nonneg_left (norm_nonneg _))
        (le_add_of_nonneg_right (norm_nonneg _))
    apply (step_estimate (a := q'-q) (b := d'-d) (c := z'-z) hl H (hm _ _ _ H)).trans
    calc
      _ ≤ K*(C*h)*(‖z'‖+‖z‖)*(C*h) + L*(‖z'‖+‖z‖)*(C*h^2) + L*(C*h)*‖z'-z‖ := by
        gcongr
      _ ≤ _ := by
        linarith only [show 0 ≤ K*C^2*h*‖z'-z‖ by positivity]
  have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (dg s hs).hasDerivWithinAt) bd (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa only [g,line,one_smul,add_sub_cancel,zero_smul,add_zero,sub_zero,norm_one,mul_one] using H

#print axioms moving
end EMKG.Full.Selector.Rect
