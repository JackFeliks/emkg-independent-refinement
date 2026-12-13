import ConstraintClosure
import ConstraintEulerMetric

/-! Integrated Hamiltonian with general lapse, vanishing shift and zero
primary momenta. Neither the scalar nor the spatial momentum constraint
is imposed. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical Finset
open scoped Matrix ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 24576

open MeasureTheory
variable {κ : ℝ} {f : Fields}

theorem bare_normal (hk : κ ≠ 0) (e μ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (hb : ∀ z, shift (f.X z) = 0) (hn : ∀ z, N (f.P z) = 0) (hs : ∀ z, shift (f.P z)=0)
    (t : ℝ) :
    continuumH κ e μ f t = spatialIntegral (fun z => N (f.X z) * H κ e μ f z) t := by
  let L := fun z => continuumDensity κ e μ (fieldJet f z)
  let A := fun z => N (f.X z) * H κ e μ f z
  let B := fun z => N (f.X z) * vol (f.X z) * spatialScalar f.X z
  have E : (fun z => curvature κ (f.X z) (spatialD f.X z)) =
      fun z => (L z - A z) - B z / κ := by
    funext z
    have V : vol (f.X z) ≠ 0 := (Real.sqrt_pos.mpr (hf.det z)).ne'
    have D (i j : Axis) : shift (spatialD f.X z i) j = 0 := by
      rw [Planar.shift_spatial hf.X]
      simp [hb,spatialD]
    simp only [L,A,B,← normal_density κ e μ hk hf,continuumDensity,fieldJet,transport,driver,
      kinetic_factor,D,hb,hn,hs,Pi.zero_apply,mul_zero,zero_mul,add_zero,zero_add,sum_const_zero,
      normalMatterEnergy]
    field_simp
    ring
  have Lc : Continuous L := continuous_iff_continuousAt.mpr fun z =>
    (continuumDensity_smooth κ e μ f hf z).continuousAt.comp (fieldJet_continuous f hf).continuousAt
  have Ac : Continuous A := ((lapse_smooth hf).mul (H_smooth κ e μ hf)).continuous
  have Rc : ContDiff ℝ ∞ (spatialScalar f.X) := contDiff_iff_contDiffAt.mpr fun _ =>
    spatialScalar_reg (by simp) hf (field_smooth hf).contDiffAt
  have Bc : Continuous B := (((lapse_smooth hf).mul (volume_smooth hf)).mul Rc).continuous
  have K := curvature_integral κ f.X hf.X hf.det hp.X t
  rw [E,spatialIntegral_sub (Lc.sub Ac) (Bc.div_const κ),spatialIntegral_sub Lc Ac,
    show spatialIntegral (fun z => B z / κ) t = spatialIntegral B t / κ by
      unfold spatialIntegral; rw [integral_div]] at K
  change spatialIntegral L t - spatialIntegral A t - spatialIntegral B t / κ =
    -spatialIntegral B t / κ at K
  change spatialIntegral L t = spatialIntegral A t
  rw [neg_div] at K
  linarith only [K]

#print axioms bare_normal
end EMKG.Full.Geometry.Charged.Jets.ADM
