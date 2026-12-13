import GaugeBarePoint

/-! A nonconstant weight on the spatial torus differentiates against the
boundary current. Primary constraints are needed only on the tested slice
when omitting the gauge term. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open MeasureTheory Set ConstraintContact
variable {κ : ℝ} {f : Fields} {s : Scalar}

theorem density_test (κ e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    Test (fun z => continuumDensity κ e μ (fieldJet f z)) := by
  apply test (density_field_smooth κ e μ hf)
  intro t x y h
  simp only [density_zero,Function.comp_apply,← observation_zero f hf,
    oProfile_periodic f hf hp 0 t x y h]

theorem adm_gauge_test (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f) :
    Test (fun z => admDensity κ e μ f z + gaugeDensity κ f z) := by
  have E := (density_test κ e μ hf hp).sub
    (Linked.sum fun i => (bareCurrent_test κ hf hp i).spatial i)
  simpa only [full_pointwise hk e μ hf,dx,add_sub_cancel_right] using E

theorem gaugeDensity_test (hk : κ ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f) :
    Test (gaugeDensity κ f) := by
  have E := (adm_gauge_test hk 0 0 hf hp).sub (admDensity_test κ 0 0 hf hp)
  simpa only [add_sub_cancel_left] using E

theorem full_smeared (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (t : ℝ) :
    spatialIntegral (fun z => s z * continuumDensity κ e μ (fieldJet f z)) t =
      spatialIntegral (fun z =>
        s z * (admDensity κ e μ f z + gaugeDensity κ f z) -
          ∑ i, dx s i z * bareCurrent κ f i z) t := by
  have E := smear S (adm_gauge_test hk e μ hf hp) (bareCurrent_test κ hf hp) t
  unfold weakWork at E
  simpa only [full_pointwise hk e μ hf,localRate] using E.symm

theorem bare_smeared (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (S : Test s) (t : ℝ) (h : ∀ x ∈ cube, primaryZero f (t,x)) :
    spatialIntegral (fun z => s z * continuumDensity κ e μ (fieldJet f z)) t =
      spatialIntegral (fun z => s z * admDensity κ e μ f z -
        ∑ i, dx s i z * bareCurrent κ f i z) t := by
  rw [full_smeared hk e μ hf hp S]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp only [gaugeDensity_zero κ (h x hx),add_zero]

theorem bare_slice (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (t : ℝ) (h : ∀ x ∈ cube, primaryZero f (t,x)) :
    continuumH κ e μ f t = spatialIntegral (admDensity κ e μ f) t := by
  simpa [continuumH,dx,spatialD] using
    (bare_smeared hk e μ hf hp (Linked.const 1) t h)

#print axioms full_smeared
#print axioms bare_smeared
#print axioms bare_slice
end EMKG.Full.Geometry.Charged.Jets.ADM
