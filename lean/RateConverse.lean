import RateInitial

/-! On a constraint-preserving slab both smeared defects and the primary
monitor vanish, including the endpoints. Only one time derivative of the
geometric constraints is used, with no variational or analytic hypothesis. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

private theorem slice_dx_zero {u : Scalar} {t : ℝ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ x : Spatial, u (t,x) = 0) (i : Axis) (x : Spatial) : dx u i (t,x) = 0 := by
  rw [dx,spatial_trace hu (hg:=contDiff_const (c:=(0:ℝ))) h]
  simp [spatialD]

private theorem slice_integral_zero {u : Scalar} {t : ℝ} (h : ∀ x : Spatial, u (t,x) = 0) :
    spatialIntegral u t = 0 := by
  unfold spatialIntegral
  simp [h]

theorem gap_zero {κ e μ T : ℝ} {f : Fields} (hk : κ ≠ 0) (hf : RegularFields f)
    (hp : PeriodicFields f) (h : ConstraintsOn κ e μ T f) (c : Coeff) {s : Scalar}
    (S : Test s) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    monitor f t = 0 ∧ normalGap κ e μ f c s t = 0 ∧ ∀ i, tangentGap κ e μ f i s t = 0 := by
  have H0 (x : Spatial) : H κ e μ f (t,x) = 0 := by
    rw [H,(h.actual t ht x).1.1,mul_zero]
  have M0 (i : Axis) (x : Spatial) : M κ e f i (t,x) = 0 := by
    rw [M,(h.actual t ht x).1.2 i,mul_zero]
  have J0 (i : Axis) (x : Spatial) : raised κ e f i (t,x) = 0 := by simp [raised,M0]
  have DH (x : Spatial) : dt (H κ e μ f) (t,x) = 0 := by
    have R : dt (hamC κ e μ f) (t,x) = 0 := h.scalar 1 t ht x
    unfold H
    rw [RateM.dt_mul ((volume_smooth hf).neg.div_const κ) (hamC_smooth κ e μ hf),
      (h.actual t ht x).1.1,R,mul_zero,mul_zero,add_zero]
  have DM (i : Axis) (x : Spatial) : dt (M κ e f i) (t,x) = 0 := by
    have R : dt (momC κ e f i) (t,x) = 0 := h.momentum i 1 t ht x
    unfold M
    rw [RateM.dt_mul (((contDiff_const (c:=(-2:ℝ))).mul (volume_smooth hf)).div_const κ)
      (momC_smooth κ e i hf),(h.actual t ht x).1.2 i,R,mul_zero,mul_zero,add_zero]
  refine ⟨slice_integral_zero (fun x => (squares_zero _ _ _).mpr (h.actual t ht x).2.1),?_,?_⟩
  · rw [(normal_local hk e μ hf hp c).2 s S]
    apply slice_integral_zero
    intro x
    apply mul_eq_zero_of_right
    rw [defectH,DH,normalRate,zero_sub,neg_eq_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [slice_dx_zero ((beta_smooth hf i).mul (H_smooth κ e μ hf)) (t:=t)
          (fun y => mul_eq_zero_of_right _ (H0 y)),
        slice_dx_zero ((lapse_smooth hf).mul (raised_test κ e hf hp i).left) (t:=t)
          (fun y => mul_eq_zero_of_right _ (J0 i y)),J0,mul_zero,add_zero,add_zero]
  · intro i
    rw [(tangent_local κ e μ hf hp i).2 s S]
    apply slice_integral_zero
    intro x
    apply mul_eq_zero_of_right
    rw [defectM,DM,tangentRate,zero_sub,neg_eq_zero,H0,mul_zero,zero_add]
    apply Finset.sum_eq_zero
    intro j _
    rw [slice_dx_zero ((beta_smooth hf j).mul (M_smooth κ e hf i)) (t:=t)
      (fun y => mul_eq_zero_of_right _ (M0 i y)),M0,mul_zero,add_zero]

#print axioms gap_zero
end EMKG.Full.Geometry.Charged.Jets.ADM
