import HomogeneousLaw
import OrientedVariation

/-! At zero potential the finite signed scalar readout and its continuum
counterpart have the same first variation on homogeneous fields. The
ordinary difference slot absorbs a correction with zero first jet. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.ExactTest
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576

private def factor (θ : ℝ) (u : Plane) : Plane :=
  let c := dslope Real.cos 0 θ
  let s := dslope Real.sin 0 θ
  (s*u.2-c*u.1-u.2,u.1-(s*u.1+c*u.2))

private theorem factor_zero (u : Plane) : factor 0 u = 0 := by
  ext <;> simp [factor,dslope_same,Real.deriv_sin,Real.deriv_cos]

private theorem factor_diff {θ : ℝ → ℝ} {u : ℝ → Plane}
    (ht : DifferentiableAt ℝ θ 0) (hu : DifferentiableAt ℝ u 0) :
    DifferentiableAt ℝ (fun r => factor (θ r) (u r)) 0 := by
  have hc := (MatterLift.analytic_divided_difference Real.cos (fun _ => Real.analyticAt_cos)
    (θ 0)).differentiableAt.comp 0 ht
  have hs := (MatterLift.analytic_divided_difference Real.sin (fun _ => Real.analyticAt_sin)
    (θ 0)).differentiableAt.comp 0 ht
  exact (((hs.mul hu.snd).sub (hc.mul hu.fst)).sub hu.snd).prodMk
    (hu.fst.sub ((hs.mul hu.fst).add (hc.mul hu.snd)))

private def corr (e h a : ℝ) (u : Plane) : Plane :=
  (e*a) • factor (e*h*a) u

private theorem readout_corr (e h a : ℝ) (u : Plane) :
    MatterLift.scalarReadout e h a u (corr e h a u) = chargedD e a u 0 := by
  ext <;> simp [MatterLift.scalarReadout,chargedD,corr,factor] <;> ring

private theorem corr_rate (e h : ℝ) {v : ℝ → ℝ} {u : ℝ → Plane}
    (hv : DifferentiableAt ℝ v 0) (hu : DifferentiableAt ℝ u 0) (z : v 0 = 0) :
    HasDerivAt (fun r => corr e h (v r) (u r)) 0 0 := by
  have f := factor_diff (hv.const_mul (e*h)) hu
  have d := (hv.const_mul e).hasDerivAt.smul f.hasDerivAt
  refine d.congr_deriv ?_
  simp [z,factor_zero]

private def lift (e h : ℝ) (x : CanonicalPoint) : OJet :=
  ((x.1.1,x.1.2,0,0), (x.2.1.2,x.2.2.2), (x.2.1.1,x.2.2.1),
    (fun _ => x.2.1.2,fun i => corr e h (x.2.1.1 i) x.2.1.2), 0)

private theorem lift_zero (e h : ℝ) (a : CanonicalPoint) (ha : a.2.1.1 = 0) :
    lift e h a = identify (zeroJet a) := by
  have d : (fun i => corr e h (a.2.1.1 i) a.2.1.2) = 0 := by
    funext i
    simp [ha,corr]
  unfold lift
  rw [d]
  rfl

private theorem lift_value (κ e μ h : ℝ) (x : CanonicalPoint) :
    oDensity κ e μ h (lift e h x) = homogeneousH κ e μ x := by
  have hr (X : V) : repair κ X 0 = 0 := by simp [repair,L,q,N,shift]
  have mag : MatterLift.magneticReadout e h 0 = 0 := by simp [MatterLift.magneticReadout]
  simp only [homogeneousH,zeroJet,lift,oDensity,continuumDensity,gravity,MatterLift.orientedEnergy,
    Pi.zero_apply,readout_corr,mag,hr,add_zero]

private theorem line {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (u w : B) :
    HasDerivAt (fun r : ℝ => u + r • w) w 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u

private theorem lift_rate (e h : ℝ) (a w : CanonicalPoint) (ha : a.2.1.1 = 0) :
    HasDerivAt (fun r : ℝ => lift e h (a + r • w)) (identify (zeroJet w)) 0 := by
  have d (i : Axis) : HasDerivAt (fun r : ℝ =>
      corr e h ((a+r • w).2.1.1 i) (a+r • w).2.1.2) 0 0 :=
    corr_rate e h (v := fun r => a.2.1.1 i + r • w.2.1.1 i)
      (u := fun r => a.2.1.2 + r • w.2.1.2) (line _ _).differentiableAt
      (line _ _).differentiableAt (by simp [ha])
  exact ((line a.1.1 w.1.1).prodMk ((line a.1.2 w.1.2).prodMk
    (hasDerivAt_const _ (0 : (Axis → V) × (Axis → V))))).prodMk
    (((line a.2.1.2 w.2.1.2).prodMk (line a.2.2.2 w.2.2.2)).prodMk
      (((line a.2.1.1 w.2.1.1).prodMk (line a.2.2.1 w.2.2.1)).prodMk
        (((hasDerivAt_pi.mpr fun _ : Axis => line a.2.1.2 w.2.1.2).prodMk
          (hasDerivAt_pi.mpr d)).prodMk (hasDerivAt_const _ (0 : MatterLift.Tensor)))))

theorem local_work (κ e μ h : ℝ) (a w : CanonicalPoint)
    (hd : 0 < (q a.1.1).det) (hn : 0 < N a.1.1) (ha : a.2.1.1 = 0) :
    HasDerivAt (fun r : ℝ => homogeneousH κ e μ (a + r • w))
      (odot (oGrad κ e μ h (identify (zeroJet a))) (identify (zeroJet w))) 0 := by
  rw [oGrad_pair]
  have sm := (oDensity_smooth κ e μ h (identify (zeroJet a)) hd hn).differentiableAt
    (by norm_num)
  have rate := sm.hasFDerivAt.comp_hasDerivAt_of_eq 0 (lift_rate e h a w ha)
    (by simpa using (lift_zero e h a ha).symm)
  simpa only [Function.comp_def,lift_value] using rate

#print axioms local_work
end EMKG.Full.Geometry.Charged.ExactTest
