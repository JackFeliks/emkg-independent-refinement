import GravityEquationFields

noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Spatial and space-time compatibility follow from the regular fields.
Spatial differentiation of the continuum law is only along its own
time slice, so the resulting statement includes both endpoints. -/

theorem observed_regular (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (observed f) := hf.P.prodMk (contDiff_pi.mpr fun _ =>
  (contDiff_infty_iff_fderiv.mp hf.X).2.clm_apply contDiff_const)

theorem gradient_d (f : Fields) (hf : RegularFields f) (z a : SpaceTime) (i : I) :
    (fderiv ℝ (observed f) z a).2 i = fderiv ℝ (fderiv ℝ f.X) z a (direction i) := by
  let L : Input →L[ℝ] V := bounded {
    toFun := fun u => u.2 i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have d := congrArg (fun A : SpaceTime →L[ℝ] V => A a) (L.hasFDerivAt.comp z
    ((observed_regular f hf).differentiable (by simp) z).hasFDerivAt).fderiv
  have g := ((contDiff_infty_iff_fderiv.mp hf.X).2.differentiable (by simp) z).hasFDerivAt
  have p := congrArg (fun A : SpaceTime →L[ℝ] V => A a)
    (g.clm_apply (hasFDerivAt_const (direction i) z)).fderiv
  refine d.symm.trans ?_
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,map_zero,zero_add] at p
  exact p

theorem curl (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i j : I) :
    (spatialD (observed f) z i).2 j = (spatialD (observed f) z j).2 i := by
  simp only [spatialD,gradient_d f hf]
  have h : ContDiffAt ℝ 2 f.X z := hf.X.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat))))
  exact (h.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

theorem canonical_gravity (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime)
    (hκ : κ ≠ 0) (hp : (q (f.X z)).PosDef) :
    kinematics (euler (continuumFlux κ e μ f)) z = source κ e μ (fieldJet f z) +
      ∑ i, GravitySymbol.principal κ (f.X z) (axis i) (spatialD (observed f) z i) := by
  rw [euler_assembled κ e μ f hf, assembled_principal κ _ hκ hp (hf.lapse _) _ (curl f hf z)]

theorem time_kinematics (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    fderiv ℝ (observed f) z timeAxis = kinematics (timeField f) z := by
  apply Prod.ext
  · let L : Input →L[ℝ] V := bounded {
      toFun := Prod.fst
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact congrArg (fun A : SpaceTime →L[ℝ] V => A timeAxis) (L.hasFDerivAt.comp z
      ((observed_regular f hf).differentiable (by simp) z).hasFDerivAt).fderiv.symm
  · funext i
    rw [gradient_d f hf]
    have h : ContDiffAt ℝ 2 f.X z := hf.X.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat))))
    rw [(h.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq timeAxis (direction i)]
    have g := ((contDiff_infty_iff_fderiv.mp hf.X).2.differentiable (by simp) z).hasFDerivAt
    have p := congrArg (fun A : SpaceTime →L[ℝ] V => A (direction i))
      (g.clm_apply (hasFDerivAt_const timeAxis z)).fderiv
    symm
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      zero_apply,map_zero,zero_add] at p
    exact p

#print axioms observed_regular
#print axioms gradient_d
#print axioms curl
#print axioms canonical_gravity
#print axioms time_kinematics
end EMKG.Full.GravityEquation
