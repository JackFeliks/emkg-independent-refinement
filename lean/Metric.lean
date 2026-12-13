import TimeLocal

/-! Pointwise metric estimates transferred through a Hilbert realization.
The multiplier acts on the reconstructed coefficient field before
integration. Only almost-everywhere evaluation identities are required. -/

noncomputable section
namespace EMKG.Uniform
open MeasureTheory
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192

theorem chart_derivative {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set D) (A : D → F)
    (compact : IsCompact K) (smooth : ∀ x ∈ K, ContDiffAt ℝ 1 A x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖A x‖ ≤ B ∧ ‖fderiv ℝ A x‖ ≤ B := by
  obtain ⟨a,ha⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn A K from fun x hx => (smooth x hx).continuousAt.continuousWithinAt)
  obtain ⟨b,hb⟩ := compact.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ A) K from fun x hx =>
      ((smooth x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  exact ⟨max 0 (max a b),le_max_left _ _,fun x hx =>
    ⟨(ha x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hb x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

structure MetricData {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (M : V → TimeRef.Form V)
    (weak : V →ₗ[ℝ] W) (w : V) (c C r : ℝ) : Type 1 where
  Y : Type
  [yn : NormedAddCommGroup Y]
  [yi : InnerProductSpace ℝ Y]
  H : Type
  [hn : NormedAddCommGroup H]
  [hi : InnerProductSpace ℝ H]
  D : Type
  [dn : NormedAddCommGroup D]
  [ds : NormedSpace ℝ D]
  X : Type
  [xm : MeasurableSpace X]
  μ : Measure X
  I : V →ₗᵢ[ℝ] Y
  S : V → Y →L[ℝ] Y
  eval : Y → X → H
  repr : ∀ v e f, M v e f = inner ℝ (S v (I e)) (I f)
  integrable : ∀ u v, Integrable (fun x => inner ℝ (eval u x) (eval v x)) μ
  pairing : ∀ u v, inner ℝ u v = ∫ x, inner ℝ (eval u x) (eval v x) ∂μ
  K : Set D
  convex : Convex ℝ K
  compact : IsCompact K
  A : D → H →L[ℝ] H
  state : V → X → D
  anchor : ∀ᵐ x ∂μ, state w x ∈ K
  act : ∀ v e, ∀ᵐ x ∂μ, eval (S v (I e)) x = A (state v x) (eval (I e) x)
  positive : ∀ p ∈ K, ∀ h, c*‖h‖^2 ≤ inner ℝ (A p h) h
  sym : ∀ p ∈ K, ∀ h k, inner ℝ (A p h) k = inner ℝ (A p k) h
  smooth : ∀ p ∈ K, ContDiffAt ℝ 1 A p
  B : ℝ
  L : ℝ
  hB : 0 ≤ B
  hC : 0 ≤ C
  bound : ∀ p ∈ K, ‖A p‖ ≤ C ∧ ‖fderiv ℝ A p‖ ≤ B
  scale : B*L ≤ C
  nearby : ∀ v, ‖weak (v-w)‖ ≤ r → ∀ᵐ x ∂μ,
    state v x ∈ K ∧ ‖state v x-state w x‖ ≤ L*‖weak (v-w)‖

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {M : V → TimeRef.Form V} {weak : V →ₗ[ℝ] W} {w : V} {c C r : ℝ}

attribute [local instance] MetricData.yn MetricData.yi MetricData.hn MetricData.hi
  MetricData.dn MetricData.ds MetricData.xm

theorem MetricData.bounds (d : MetricData M weak w c C r) :
    (∀ e, c*‖e‖^2 ≤ M w e e) ∧ (∀ e v, M w e v ≤ C*‖e‖*‖v‖) ∧
    (∀ u v, M w u v = M w v u) ∧ (∀ v : V, ‖weak (v-w)‖ ≤ r →
      ∀ e : V, |M v e e - M w e e| ≤ C*‖weak (v-w)‖*‖e‖^2) := by
  have sqint (u : d.Y) : Integrable (fun x => ‖d.eval u x‖^2) d.μ := by
    simpa only [real_inner_self_eq_norm_sq] using d.integrable u u
  have sqeq (u : d.Y) : ‖u‖^2 = ∫ x, ‖d.eval u x‖^2 ∂d.μ := by
    simpa only [real_inner_self_eq_norm_sq] using d.pairing u u
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    rw [d.repr,d.pairing,← d.I.norm_map e,sqeq,← integral_const_mul]
    refine integral_mono_ae ((sqint _).const_mul _) (d.integrable _ _) ?_
    filter_upwards [d.anchor,d.act w e] with x hx ex
    rw [ex]
    exact d.positive _ hx _
  · intro e v
    have est : ‖d.S w (d.I e)‖ ≤ C*‖e‖ := by
      have cp := d.hC
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,← d.I.norm_map e,sqeq,sqeq,← integral_const_mul]
      refine integral_mono_ae (sqint _) ((sqint _).const_mul _) ?_
      filter_upwards [d.anchor,d.act w e] with x hx ex
      rw [ex,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (((d.A _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (d.bound _ hx).1 (norm_nonneg _))) 2
    rw [d.repr,← d.I.norm_map v]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right est (norm_nonneg _))
  · intro u v
    rw [d.repr,d.repr,d.pairing,d.pairing]
    apply integral_congr_ae
    filter_upwards [d.anchor,d.act w u,d.act w v] with x hx eu ev
    rw [eu,ev]
    exact d.sym _ hx _ _
  · intro v hv e
    rw [d.repr,d.repr,d.pairing,d.pairing,← integral_sub (d.integrable _ _) (d.integrable _ _),
      ← d.I.norm_map e,sqeq,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae ((d.integrable _ _).sub (d.integrable _ _)).abs ((sqint _).const_mul _) ?_)
    filter_upwards [d.anchor,d.nearby v hv,d.act v e,d.act w e] with x hx hvx ev ew
    have diff : ‖d.A (d.state v x) - d.A (d.state w x)‖ ≤ C*‖weak (v-w)‖ := by
      have mv := d.convex.norm_image_sub_le_of_norm_fderiv_le
        (fun p hp => (d.smooth p hp).differentiableAt_one)
        (fun p hp => (d.bound p hp).2) hx hvx.1
      refine mv.trans ((mul_le_mul_of_nonneg_left hvx.2 d.hB).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right d.scale (norm_nonneg _)
    rw [ev,ew,← inner_sub_left,← sub_apply,sq,← mul_assoc (C*‖weak (v-w)‖)]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (((d.A (d.state v x) - d.A (d.state w x)).le_opNorm (d.eval (d.I e) x)).trans
        (mul_le_mul_of_nonneg_right diff (norm_nonneg _))) (norm_nonneg _))

#print axioms chart_derivative
#print axioms MetricData.bounds
end EMKG.Uniform
