import GowdyDensity
import GowdyWork
import GowdyCurvatureWork

/-! Reconstruction of the unrestricted torus Hamiltonian law on the actual
curved scalar fields. Both spatial boundary currents are retained pointwise. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Profile
open Set Physical MeasureTheory Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff
variable {κ : ℝ} (d : Profile κ)
set_option maxHeartbeats 1300000

theorem pointwise_work (hk : κ ≠ 0) (e : ℝ) (H : Fields) (hs : ContDiff ℝ ∞ (fieldValue H)) (z : SpaceTime) :
    odot (continuumFlux κ e 0 d.fields z) (fieldJet H z) =
      (pointOmega (timeField d.fields z) (fieldValue H z) + ∑ i, spatialD (d.workFlux H i) z i)
      + ∑ i, spatialD (d.curvatureFlux H.X i) z i := by
  simp only [continuumFlux,represent_pair,d.jet hk]
  have con := d.timeU z
  have mc := d.spaceU z
  rw [density_variation κ (d.m z) (rad z) (dt d.u z) (dx d.u z) e (d.φ z) (dt d.φ z) (dx d.φ z) (fieldJet H z) hk (Real.exp_pos _) (Real.exp_pos _)
    (by linarith only [con]) (by linarith only [mc])]
  have cv := d.curvature_fderiv hk H.X hs.fst.fst z
  rw [d.spatial_jet hk] at cv
  change fderiv ℝ (curvaturePair κ) (config _ _,jetX _ _ _) (H.X z,spatialD H.X z) = _ at cv
  change fderiv ℝ (curvaturePair κ) (config _ _,jetX _ _ _) (H.X z,spatialD H.X z) + _ = _
  rw [cv,curvatureWork]
  linarith only [d.work_balance hk H hs z]

theorem first_variation_at (hk : κ ≠ 0) (e t : ℝ) (H : Fields) (hs : ContDiff ℝ ∞ (fieldValue H))
    (hp : PeriodicFields H) :
    HasDerivAt (fun r : ℝ => continuumH κ e 0 (perturb d.fields H r) t)
      (spatialIntegral (fun z => pointOmega (timeField d.fields z) (fieldValue H z)) t) 0 := by
  have hf := d.regular hk
  let B := fun z => pointOmega (timeField d.fields z) (fieldValue H z)
  let W := fun z => ∑ i, spatialD (d.workFlux H i) z i
  have hc : Continuous B := pointOmega_continuous (timeField_smooth d.fields hf).continuous hs.continuous
  have hw : Continuous W := continuous_finsetSum _ fun i _ =>
    (field_derivative_smooth (d.workFlux_smooth H hs i) (direction i)).continuous
  have eq := d.pointwise_work hk e H hs
  have main := continuum_variation κ e 0 d.fields H hf (testJet_continuous H hs) t
  change HasDerivAt (fun r : ℝ => continuumH κ e 0 (perturb d.fields H r) t) _ 0
  simp only [continuumH,spatialIntegral,fieldJet_perturb d.fields H hf hs]
  apply main.congr_deriv
  change spatialIntegral (fun z => odot (continuumFlux κ e 0 d.fields z) (fieldJet H z)) t = spatialIntegral B t
  simp only [eq]
  exact (spatialIntegral_add_divergence (hc.add hw) _ (d.curvatureFlux_smooth hs.fst.fst)
    (d.curvatureFlux_periodic hp.X) t).trans
    (spatialIntegral_add_divergence hc _ (d.workFlux_smooth H hs) (d.workFlux_periodic H hp) t)

theorem variational_law (hk : κ ≠ 0) (e T : ℝ) : VariationalLaw κ e 0 T d.fields :=
  fun t _ H hs hp => d.first_variation_at hk e t H hs hp

theorem gauss_field (e : ℝ) (z : SpaceTime) : continuumGauss e d.fields z = 0 := by
  simp [continuumGauss,fields,spatialD,charge,Pi.zero_def]

theorem constrained_on_slab (hk : κ ≠ 0) (e T : ℝ) (he : e ≠ 0) (hT : 0 ≤ T) :
    ∃ U : Region, ConstrainedConclusion U κ e 0 T d.fields := by
  have hf := d.regular hk
  have hp := d.periodic
  obtain ⟨S,ho,hv,had,cover⟩ := zeroShift_chart d.fields.X hf.X.continuous
    (fun z => metric_positive _ _ (Real.exp_pos _) (Real.exp_pos _)) hf.lapse
    (fun z => shift_config _ _) T
  apply emkg_constrained_limit κ e 0 T hk he hT _ isOpen_univ convex_univ (subset_univ _)
    d.fields _ _ (d.variational_law hk e T) S ho hv (fun _ hm => had hm) cover (fun x _ => d.gauss_field e (0,x))
  · exact ⟨fun _ _ => hf.X.contDiffAt,fun _ _ => hf.P.contDiffAt,fun i _ _ => (hf.A i).contDiffAt,
      fun _ _ => hf.φ.contDiffAt,fun i _ _ => (hf.E i).contDiffAt,fun _ _ => hf.p.contDiffAt,
      fun z _ => hf.det z,fun z _ => hf.lapse z⟩
  · exact ⟨fun t _ => hp.X t,fun t _ => hp.P t,fun i t _ => hp.A i t,fun t _ => hp.φ t,
      fun i t _ => hp.E i t,fun t _ => hp.p t⟩

#print axioms variational_law
#print axioms constrained_on_slab
end EMKG.Full.Geometry.Gowdy.Profile
