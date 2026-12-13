import UCPre

/-! Compact-uniform estimates for averages. The local differentiation
argument is adapted from SignedQuotient in the included earlier packet. -/
noncomputable section
namespace EMKG.Full.Length
open Set
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

open Filter MeasureTheory
open scoped Topology Interval
variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
private def partialX (g : E × ℝ → F) (p : E × ℝ) :=
  fderiv ℝ (fun x => g (x, p.2)) p.1

private theorem partialX_smooth {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (partialX g) := by
  apply ContDiff.fderiv (f := fun p : E × ℝ => fun x => g (x, p.2))
    (g := fun p => p.1) _ contDiff_fst (show (∞ : WithTop ENat) + 1 ≤ ∞ by simp)
  exact hg.comp (by fun_prop : ContDiff ℝ ∞ (fun p : (E × ℝ) × E => (p.2, p.1.2)))

private theorem average_deriv {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) (x : E) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, g (y,t))
      (∫ t in (0:ℝ)..1, partialX g (x,t)) x := by
  have hp := (partialX_smooth hg).continuous
  have hK := (isCompact_singleton (x := x)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  have sub : ({x} : Set E) ×ˢ Icc (0:ℝ) 1 ⊆ (fun p => ‖partialX g p‖) ⁻¹' Iio (C+1) :=
    fun p h => (hC p h).trans_lt (lt_add_one _)
  obtain ⟨U,V,ho,_,hx,ht,hb⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (isOpen_Iio.preimage hp.norm) sub
  have hc (y : E) : Continuous (fun t => g (y,t)) := hg.continuous.comp (by fun_prop)
  have hc' : Continuous (fun t => partialX g (x,t)) := hp.comp (by fun_prop)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => g (y,t)) (F' := fun y t => partialX g (y,t))
    (bound := fun _ => C+1) (ho.mem_nhds (singleton_subset_iff.mp hx))
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) hc'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun t h y hy => ?_
    rw [Set.uIoc_of_le zero_le_one] at h
    exact le_of_lt (hb (mk_mem_prod hy (ht (Ioc_subset_Icc_self h))))
  · refine Eventually.of_forall fun t _ y _ => ?_
    exact ((hg.comp (by fun_prop : ContDiff ℝ ∞ (fun z : E => (z,t)))).differentiable
      (by simp) y).hasFDerivAt


private theorem uc_partial {n : ℕ} {f : ι → E × ℝ → F} (u : UC (n+1) f) :
    UC n (fun a => partialX (f a)) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  have eq : (fun a => partialX (f a)) = fun a p => (fderiv ℝ (f a) p).comp L := by
    funext a p
    have H : HasFDerivAt (fun x : E => (x,p.2)) L p.1 := by
      exact (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    exact (((u.smooth a).differentiable (by simp) p).hasFDerivAt.comp p.1 H).fderiv
  rw [eq]
  exact u.der.clm ((ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip L)

theorem UC.avg {n : ℕ} {f : ι → E × ℝ → F} (u : UC n f) :
    UC n (fun a x => ∫ t in (0:ℝ)..1, f a (x,t)) := by
  refine ⟨fun a => smooth_average (u.smooth a),?_⟩
  intro K hc j hj
  induction j generalizing F n with
  | zero =>
    obtain ⟨B,hB,b⟩ := u.bound _ (hc.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))) 0 hj
    refine ⟨B,hB,fun a x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have H : ∀ t ∈ Ι (0:ℝ) 1, ‖f a (x,t)‖ ≤ B := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      simpa only [norm_iteratedFDeriv_zero] using b a (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const H
  | succ j ih =>
    obtain ⟨B,hB,b⟩ := ih (uc_partial (u.mono hj)) (le_refl j)
    refine ⟨B,hB,fun a x hx => ?_⟩
    have eq : fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, f a (y,t)) =
        fun y => ∫ t in (0:ℝ)..1, partialX (f a) (y,t) :=
      funext fun y => (average_deriv (u.smooth a) y).fderiv
    rw [← norm_iteratedFDeriv_fderiv,eq]
    exact b a x hx

#print axioms UC.avg
end EMKG.Full.Length
