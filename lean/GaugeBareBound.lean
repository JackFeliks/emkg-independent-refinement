import GaugeProject

/-! Integrated square bounds for spatial tests against the canonical
velocity. Division by the monitor is avoided at zero. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open MeasureTheory Set

theorem flux_work_continuous (κ e μ : ℝ) {f u : Fields} (hf : RegularFields f)
    (hu : ContDiff ℝ ∞ (fieldValue u)) :
    Continuous (fun z => odot (continuumFlux κ e μ f z) (fieldJet u z)) := by
  simp only [continuumFlux,represent_pair]
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (((continuumDensity_smooth κ e μ f hf z).fderiv_right (m:=∞) (by simp)).continuousAt.comp
    (fieldJet_continuous f hf).continuousAt).clm_apply (testJet_continuous u hu).continuousAt

private theorem scale_integral (u : Scalar) (r t : ℝ) :
    spatialIntegral (fun z => r * u z) t = r * spatialIntegral u t := by
  simp only [spatialIntegral,integral_const_mul]

theorem integrate_square {f : Fields} (hf : RegularFields f) {u : Scalar} (hu : Continuous u)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ cube,
      (u (t,x))^2 ≤ C * squares (πN f) (πB f) (t,x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) 1, (spatialIntegral u t)^2 ≤ K * monitor f t := by
  let V := spatialIntegral (fun _ => 1) 0
  have Vp : 0 ≤ V := integral_nonneg (fun _ => zero_le_one)
  refine ⟨V*C,mul_nonneg Vp hc,?_⟩
  intro t ht
  let S := squares (πN f) (πB f)
  have Sc : Continuous S := (squares_smooth (πN_smooth hf) (πB_smooth hf)).continuous
  have E (r : ℝ) : 0 ≤ V * (r*r) + (2*spatialIntegral u t)*r + C * monitor f t := by
    have B : Continuous (fun _ : SpaceTime => (r*r) * (1:ℝ)) := continuous_const
    have A : Continuous (fun z => (2*r) * u z) := continuous_const.mul hu
    have Q : Continuous (fun z => (r*r)*1 + (2*r)*u z) := B.add A
    have J : Continuous (fun z => C*S z) := continuous_const.mul Sc
    have H : 0 ≤ spatialIntegral (fun z => (r*r)*1 + (2*r)*u z + C*S z) t := by
      apply setIntegral_nonneg measurableSet_Icc
      intro x hx
      have p : (u (t,x))^2 ≤ C*S (t,x) := h t ht x hx
      nlinarith only [p,sq_nonneg (r + u (t,x))]
    rw [spatialIntegral_add Q J,spatialIntegral_add B A,scale_integral,scale_integral,
      scale_integral] at H
    change 0 ≤ r*r*V + (2*r)*spatialIntegral u t + C*monitor f t at H
    linarith only [H]
  have D := discrim_le_zero E
  unfold discrim at D
  linarith only [D]

#print axioms integrate_square
#print axioms flux_work_continuous
end EMKG.Full.Geometry.Charged.Jets.ADM
