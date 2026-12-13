import ChargedTrace

/-! Compact time-derivative bounds quantify the error of matching the
Hamiltonian first derivative on one spatial slice. No evolution after that
slice is required to obtain these estimates. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged
open Physical Set
open scoped ContDiff
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

private theorem fixed_space_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : SpaceTime → V} (h : ContDiff ℝ ∞ F) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun r : ℝ => F (r,x)) (fderiv ℝ F (t,x) timeAxis) t :=
  (h.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem linear_from_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : SpaceTime → V} (h : ContDiff ℝ ∞ F) (zero : ∀ x, F (0,x) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube, ‖F (t,x)‖ ≤ C*t := by
  have K : IsCompact (Icc (0:ℝ) 1 ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := K.exists_bound_of_continuousOn
    (field_derivative_smooth h timeAxis).continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht x hx
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun r => F (r,x)) (f':=fun r => fderiv ℝ F (r,x) timeAxis)
    (a:=0) (b:=1) (C:=max C 0)
    (fun r _ => (fixed_space_derivative h x r).hasDerivWithinAt)
    (fun r hr => (hC (r,x) ⟨Ico_subset_Icc_self hr,hx⟩).trans (le_max_left _ _)) t ht
  simpa only [zero x,sub_zero] using H

theorem residual_linear (κ e μ : ℝ) {f : Fields} (hf : RegularFields f)
    (h0 : ∀ x, timeField f (0,x) = euler (continuumFlux κ e μ f) (0,x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube, ‖continuumResidual κ e μ f (t,x)‖ ≤ C*t :=
  linear_from_zero (continuumResidual_smooth κ e μ f hf)
    (fun x => sub_eq_zero.mpr (h0 x))

theorem field_value_derivative {f : Fields} (hf : RegularFields f) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun r => fieldValue f (r,x)) (timeField f (t,x)) t :=
  ((fixed_space_derivative hf.X x t).prodMk (fixed_space_derivative hf.P x t)).prodMk
    (((hasDerivAt_pi.mpr fun i => fixed_space_derivative (hf.A i) x t).prodMk
      (fixed_space_derivative hf.φ x t)).prodMk
      ((hasDerivAt_pi.mpr fun i => fixed_space_derivative (hf.E i) x t).prodMk
        (fixed_space_derivative hf.p x t)))

theorem field_quadratic {f g : Fields} (hf : RegularFields f) (hg : RegularFields g)
    (h0 : ∀ x, fieldValue f (0,x) = fieldValue g (0,x))
    (h1 : ∀ x, timeField f (0,x) = timeField g (0,x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube,
      ‖fieldValue f (t,x) - fieldValue g (t,x)‖ ≤ C*t^2 := by
  obtain ⟨C,hC,bound⟩ := linear_from_zero
    ((timeField_smooth f hf).sub (timeField_smooth g hg)) (fun x => sub_eq_zero.mpr (h1 x))
  refine ⟨C,hC,?_⟩
  intro t ht x hx
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=fun r => fieldValue f (r,x) - fieldValue g (r,x))
    (f':=fun r => timeField f (r,x) - timeField g (r,x))
    (a:=0) (b:=t) (C:=C*t)
    (fun r _ => ((field_value_derivative hf x r).fun_sub
      (field_value_derivative hg x r)).hasDerivWithinAt)
    (fun r hr => (bound r ⟨hr.1,hr.2.le.trans ht.2⟩ x hx).trans
      (mul_le_mul_of_nonneg_left hr.2.le hC)) t ⟨ht.1,le_rfl⟩
  simpa only [h0 x,sub_self,sub_zero,sq,mul_assoc] using H

#print axioms residual_linear
#print axioms field_quadratic
end EMKG.Full.Geometry.Charged
