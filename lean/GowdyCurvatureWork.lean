import GowdyCurvatureIntegral
import GowdyFieldJets

/-! Initial and later slices of the smooth profile use the same local
curvature differential, including the lapse-generated Hessian work. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy.Profile
open Physical
open scoped Matrix ContDiff
variable {κ : ℝ} (d : Profile κ)

theorem curvature_fderiv (hk : κ ≠ 0) (H : SpaceTime → V) (hs : ContDiff ℝ ∞ H) (z : SpaceTime) :
    fderiv ℝ (fun p : V × (Axis → V) => curvature κ p.1 p.2)
      (d.fields.X z,spatialD d.fields.X z) (H z,spatialD H z) =
    d.curvatureWork H z + ∑ a, spatialD (d.curvatureFlux H a) z a := by
  let F (p : V × (Axis → V)) := curvature κ p.1 p.2
  let A := (d.fields.X z,spatialD d.fields.X z)
  let B := (H z,spatialD H z)
  have hc : ContDiffAt ℝ 1 F A := Shear.curvatureRegular κ contDiffAt_fst contDiffAt_snd ((d.regular hk).det z)
  have line : HasDerivAt (fun r : ℝ => A+r • B) B 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A
  have C := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have E := curvature_tangent κ (d.m z) (rad z) (dx d.u z) (Real.exp_pos _) (Real.exp_pos _) (H z) (spatialD H z)
  change HasDerivAt (fun r : ℝ => curvature κ (d.fields.X z+r • H z)
    (fun a => spatialD d.fields.X z a+r • spatialD H z a)) _ 0 at C
  rw [d.spatial_jet hk] at C
  exact (C.unique E).trans (d.curvature_flux_identity hs z)

theorem curvature_work (hk : κ ≠ 0) (H : SpaceTime → V) (hs : ContDiff ℝ ∞ H)
    (hp : FieldPeriodic H) (t : ℝ) :
    HasDerivAt (fun r : ℝ => spatialIntegral (fun z => curvature κ (d.fields.X z+r • H z)
      (spatialD (fun y=>d.fields.X y+r • H y) z)) t)
      (spatialIntegral (fun z => rad z/κ * dx (dx d.u) z * (q (H z) 1 1 + q (H z) 2 2)) t) 0 :=
  d.curvature_work_of_jet (d.regular hk).X (d.spatial_jet hk) H hs hp t

end EMKG.Full.Geometry.Gowdy.Profile
