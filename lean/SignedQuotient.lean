import Mathlib

/-!
Joint smoothness of signed difference quotients through the zero step.
The linear direction is fixed. Extra parameters can be included in the
base space, with zero component in this direction.
-/
noncomputable section
namespace EMKG.Full
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
set_option maxHeartbeats 1300000
universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private theorem smooth_average_nat (n : ℕ) {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ n (fun x => ∫ t in (0:ℝ)..1, g (x,t)) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (average_deriv hg x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (average_deriv hg x).differentiableAt, by simp, ?_⟩
    have H : fderiv ℝ (fun x => ∫ t in (0:ℝ)..1, g (x,t)) =
        fun x => ∫ t in (0:ℝ)..1, partialX g (x,t) := funext fun x => (average_deriv hg x).fderiv
    rw [H]
    exact ih (partialX_smooth hg)

theorem smooth_average {g : E × ℝ → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, g (x,t)) :=
  contDiff_infty.mpr fun n => smooth_average_nat n hg

def signedQuotient (f : E → F) (w : E) (p : ℝ × E) : F :=
  ∫ t in (0:ℝ)..1, fderiv ℝ f (p.2 + t • (p.1 • w)) w

theorem signedQuotient_zero [CompleteSpace F] (f : E → F) (w x : E) :
    signedQuotient f w (0,x) = fderiv ℝ f x w := by
  simp [signedQuotient]

theorem signedQuotient_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (w : E) :
    ContDiff ℝ ∞ (signedQuotient f w) := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2
  exact smooth_average (g := fun p : (ℝ × E) × ℝ =>
    fderiv ℝ f (p.1.2 + p.2 • (p.1.1 • w)) w)
    ((hd.comp (by fun_prop : ContDiff ℝ ∞ (fun p : (ℝ × E) × ℝ =>
      p.1.2 + p.2 • (p.1.1 • w)))).clm_apply contDiff_const)

theorem signedQuotient_ne [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ ∞ f) (w x : E) (s : ℝ)
    (hs : s ≠ 0) : signedQuotient f w (s,x) = s⁻¹ • (f (x + s • w) - f x) := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2
  have h (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => f (x + t • (s • w)))
        (s • fderiv ℝ f (x + t • (s • w)) w) t := by
    have he : HasDerivAt (fun z : ℝ => x + z • (s • w)) (s • w) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (s • w)).const_add x
    simpa only [map_smul] using!
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t he)
  have hc : Continuous (fun t : ℝ => s • fderiv ℝ f (x + t • (s • w)) w) := by
    have hdc := hd.continuous
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul, one_smul, zero_smul, add_zero] at he
  rw [← he, inv_smul_smul₀ hs]
  rfl

#print axioms smooth_average
#print axioms signedQuotient_smooth
#print axioms signedQuotient_ne
#print axioms signedQuotient_zero
end EMKG.Full
