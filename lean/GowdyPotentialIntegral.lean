import GowdyDifferential
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A smooth compact-parameter integral and its spatial derivatives. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Potential
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Interval
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
def average (F : ℝ × SpaceTime → B) (z : SpaceTime) := ∫ s in (0:ℝ)..1, F (s,z)
def derivativeField (F : ℝ × SpaceTime → B) (p : ℝ × SpaceTime) : SpaceTime →L[ℝ] B :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ SpaceTime)

omit [CompleteSpace B] in
theorem derivativeField_smooth {F : ℝ × SpaceTime → B} (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (derivativeField F) :=
  (h.fderiv_right (by simp)).clm_comp contDiff_const

omit [CompleteSpace B] in
theorem derivative_average {F : ℝ × SpaceTime → B} (h : ContDiff ℝ ∞ F) (z : SpaceTime) :
    HasFDerivAt (average F) (average (derivativeField F) z) z := by
  let K := Icc (0:ℝ) 1 ×ˢ closedBall z 1
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hn : K.Nonempty := ⟨(0,z),⟨⟨le_rfl,zero_le_one⟩,mem_closedBall_self zero_le_one⟩⟩
  have hd := (derivativeField_smooth h).continuous
  obtain ⟨p,_,maxi⟩ := hc.exists_isMaxOn hn hd.norm.continuousOn
  have cut : ∀ᵐ s ∂volume.restrict (Ι (0:ℝ) 1), s ∈ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun s hs => ⟨hs.1.le,hs.2⟩)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F:=fun z s => F (s,z))
    (F':=fun z s => derivativeField F (s,z)) (bound:=fun _ => ‖derivativeField F p‖)
    (Metric.ball_mem_nhds z zero_lt_one)
  · exact Eventually.of_forall fun x => (h.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · exact (h.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  · exact (hd.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [cut] with s hs
    intro x hx
    exact maxi (show (s,x) ∈ K from ⟨hs,ball_subset_closedBall hx⟩)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun s x _ => (h.differentiable (by simp) (s,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right s x))

private theorem smooth_average_nat : ∀ (n : ℕ) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ × SpaceTime → E}, ContDiff ℝ ∞ F →
    ContDiff ℝ n (average F) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ F h
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun z => (derivative_average h z).continuousAt)
  | succ n ih =>
    intro E _ _ _ F h
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (derivative_average h z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (average F) = average (derivativeField F) from
      funext (fun z => (derivative_average h z).fderiv)]
    exact ih (derivativeField_smooth h)

theorem smooth_average {F : ℝ × SpaceTime → B} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (average F) :=
  contDiff_iff_forall_nat_le.mpr (fun n _ => smooth_average_nat n h)

def timeIntegral (S : Gowdy.S) (p : SpaceTime) : ℝ := ∫ t in (0:ℝ)..p.1, S (t,p.2)
def scaled (S : Gowdy.S) (w : ℝ × SpaceTime) := S (w.1*w.2.1,w.2.2)
theorem smooth_scaled {S : Gowdy.S} (h : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (scaled S) :=
  h.comp ((contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))

theorem timeIntegral_eq (S : Gowdy.S) (z : SpaceTime) :
    timeIntegral S z = z.1 * average (scaled S) z := by
  unfold timeIntegral average scaled
  simpa only [smul_eq_mul,zero_mul,one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1) (fun s => S (s,z.2)) z.1).symm

theorem smooth_timeIntegral {S : Gowdy.S} (h : ContDiff ℝ ∞ S) : ContDiff ℝ ∞ (timeIntegral S) := by
  rw [funext (timeIntegral_eq S)]
  exact contDiff_fst.mul (smooth_average (smooth_scaled h))

theorem time_timeIntegral {S : Gowdy.S} (h : ContDiff ℝ ∞ S) (z : SpaceTime) :
    dt (timeIntegral S) z = S z := by
  obtain ⟨t,x⟩ := z
  have c := h.continuous.comp (continuous_id.prodMk (continuous_const (y:=x)))
  have F : HasDerivAt (fun s => timeIntegral S (s,x)) (S (t,x)) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have G := ((smooth_timeIntegral h).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact G.unique F

end EMKG.Full.Geometry.Gowdy.Potential
