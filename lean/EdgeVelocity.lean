import EdgeAverage

/-! A moving edge with fixed displacement. Taking v in the time direction
and w in a spatial direction gives the velocity of a sampled link. -/
noncomputable section
namespace EMKG.Full
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At the fixed physical midpoint either sign of the edge reproduces
the same time derivative of the positive-tail average. -/
theorem edge_velocity [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f)
    (w x v : E) (h t s : ℝ) (hs : s = h ∨ s = -h) :
    HasDerivAt (fun a => edgeAverage f w (h, x + a • v))
      (centeredAverage (fun z => fderiv ℝ f z v) w (s, x + t • v + (h/2) • w)) t := by
  have he (g : E → F) (y : E) :
      centeredAverage g w (s, y + (h/2) • w) = edgeAverage g w (h,y) := by
    rcases hs with rfl | rfl
    · rw [centeredAverage_eq, add_sub_cancel_right]
    · rw [centeredAverage_even, centeredAverage_eq, add_sub_cancel_right]
  rw [he]
  let R (a θ : ℝ) := x + a • v + (θ*h) • w
  let G (a θ : ℝ) := f (R a θ)
  let D (a θ : ℝ) := fderiv ℝ f (R a θ) v
  have hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := by
    have hc := (contDiff_infty_iff_fderiv.mp hf).2.continuous
    unfold D R
    fun_prop
  have hG (a : ℝ) : Continuous (G a) := by
    unfold G R
    exact hf.continuous.comp (by fun_prop)
  have hc : Continuous (D t) := hD.comp (by fun_prop : Continuous (fun θ : ℝ => (t,θ)))
  have hK := (isCompact_Icc (a := t-1) (b := t+1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hn : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := D) (a := 0) (b := 1) (μ := volume)
    (bound := fun _ => C) hn (Eventually.of_forall fun a => (hG a).aestronglyMeasurable)
    ((hG t).intervalIntegrable _ _) hc.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun θ hθ a ha => ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact hC (a,θ) ⟨ha,Ioc_subset_Icc_self hθ⟩
  · refine Eventually.of_forall fun θ _ a _ => ?_
    have hr : HasDerivAt (fun b => R b θ) v a := by
      simpa only [R, one_smul] using!
        (((hasDerivAt_id' a).smul_const v).const_add x).add_const ((θ*h) • w)
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hr

#print axioms edge_velocity
end EMKG.Full
