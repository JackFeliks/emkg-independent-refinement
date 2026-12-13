import GravityEquationCoupled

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

/-! Coordinate derivatives of the observed matter variables. The
magnetic entries are genuine curls of the spatial potential. -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem direction_d (g : SpaceTime → F) (hg : ContDiff ℝ ∞ g) (z a b : SpaceTime) :
    fderiv ℝ (fun y => fderiv ℝ g y b) z a = fderiv ℝ (fderiv ℝ g) z a b := by
  have d := ((contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) z).hasFDerivAt
  have p := congrArg (fun A : SpaceTime →L[ℝ] F => A a)
    (d.clm_apply (hasFDerivAt_const b z)).fderiv
  simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add] at p
  exact p

theorem commute_time (g : SpaceTime → F) (hg : ContDiff ℝ ∞ g) (z : SpaceTime) (i : I) :
    fderiv ℝ (fun y => spatialD g y i) z timeAxis =
      spatialD (fun y => fderiv ℝ g y timeAxis) z i := by
  simp only [spatialD,direction_d g hg]
  have h : ContDiffAt ℝ 2 g z := hg.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (2 : ENat))))
  exact (h.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _

private theorem component (f : Fields) (hf : RegularFields f) (z : SpaceTime)
    (c : MatterSymbol.Input → F) (ha : ∀ x y, c (x+y) = c x+c y)
    (hs : ∀ (r : ℝ) x, c (r • x) = r • c x) :
    c (fderiv ℝ (MatterSymbol.observed f) z timeAxis) =
      fderiv ℝ (fun y => c (MatterSymbol.observed f y)) z timeAxis := by
  let L : MatterSymbol.Input →L[ℝ] F := bounded {
    toFun := c
    map_add' := ha
    map_smul' := hs }
  exact congrArg (fun A : SpaceTime →L[ℝ] F => A timeAxis)
    (L.hasFDerivAt.comp z ((matter_regular f hf).differentiable (by simp) z).hasFDerivAt).fderiv.symm

private theorem magnetic_rate (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i j : I) :
    fderiv ℝ (fun y => spatialD (f.A j) y i - spatialD (f.A i) y j) z timeAxis =
      spatialD (fun y => (timeField f y).2.1.1 j) z i -
      spatialD (fun y => (timeField f y).2.1.1 i) z j := by
  have h (a b : I) : ContDiff ℝ ∞ (fun y => spatialD (f.A b) y a) :=
    (contDiff_infty_iff_fderiv.mp (hf.A b)).2.clm_apply contDiff_const
  have d := ((h i j).differentiable (by simp) z).hasFDerivAt.fun_sub
    ((h j i).differentiable (by simp) z).hasFDerivAt
  have eq := congrArg (fun A : SpaceTime →L[ℝ] ℝ => A timeAxis) d.fderiv
  simp only [sub_apply, commute_time _ (hf.A _)] at eq
  exact eq

theorem matter_time (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    fderiv ℝ (MatterSymbol.observed f) z timeAxis = MatterSymbol.kinematics (timeField f) z := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext i
    exact component f hf z (fun x => x.1 i) (fun _ _ => rfl) (fun _ _ => rfl)
  · exact component f hf z (fun x => x.2.1) (fun _ _ => rfl) (fun _ _ => rfl)
  · funext i
    exact (component f hf z (fun x => x.2.2.1 i) (fun _ _ => rfl) (fun _ _ => rfl)).trans
      (commute_time _ hf.φ z i)
  · funext i
    exact component f hf z (fun x => x.2.2.2.1 i) (fun _ _ => rfl) (fun _ _ => rfl)
  · funext i
    refine (component f hf z (fun x => x.2.2.2.2 i) (fun _ _ => rfl) (fun _ _ => rfl)).trans ?_
    fin_cases i
    · exact magnetic_rate f hf z 1 2
    · exact magnetic_rate f hf z 2 0
    · exact magnetic_rate f hf z 0 1

#print axioms commute_time
#print axioms matter_time
end EMKG.Full.GravityEquation
