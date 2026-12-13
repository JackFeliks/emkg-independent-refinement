import PhysicalTangent

/-! Regularity of the physical tangent, and invariance under the same
periodic identification as that of the filtered spatial trial. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Relative Repair.JetVariation

theorem tangent_euler_smooth (κ e m : ℝ) (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (euler (continuumFlux κ e m f)) := by
  have ext : euler (continuumFlux κ e m f) =
      hamiltonianVelocity κ e m f ∘ (fun z : SpaceTime => (0,z.1,0,z.2)) := by
    funext z
    simp only [Function.comp_apply,hamiltonianVelocity_zero κ e m f hf,stagger_zero]
  rw [ext]
  exact (hamiltonianVelocity_smooth κ e m f hf).comp (by fun_prop)

theorem tangent_rate_smooth (v : SpaceTime → CanonicalPoint) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (coupledRate v) := by
  have df {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : SpaceTime → E}
      (hw : ContDiff ℝ ∞ w) (i : Axis) : ContDiff ℝ ∞ (fun z => spatialD w z i) :=
    (contDiff_infty_iff_fderiv.mp hw).2.clm_apply contDiff_const
  let f := asFields v
  have ha (j : Axis) : ContDiff ℝ ∞ (f.A j) := contDiff_pi.mp hv.snd.fst.fst j
  have Y : ContDiff ℝ ∞ (fun z => spatialD f.X z) := contDiff_pi.mpr (df hv.fst.fst)
  have D : ContDiff ℝ ∞ (fun z => spatialD f.φ z) := contDiff_pi.mpr (df hv.snd.fst.snd)
  have B : ContDiff ℝ ∞ (fun z => fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => (df (ha j) i).sub (df (ha i) j)
  have hj : ContDiff ℝ ∞ (fieldJet f) :=
    (hv.fst.fst.prodMk (hv.fst.snd.prodMk (Y.prodMk contDiff_const))).prodMk
      ((hv.snd.fst.snd.prodMk hv.snd.snd.snd).prodMk ((hv.snd.fst.fst.prodMk hv.snd.snd.fst).prodMk
        ((contDiff_const.prodMk D).prodMk B)))
  exact GravityEquation.extract.contDiff.comp hj

theorem rhs_smooth (κ e m : ℝ) (hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (hn : ∀ x, 0 < N (rebuild (u x)).1.1) (h : Compatible (freeze u)) :
    ContDiff ℝ ∞ (spatialRhs κ e m u) := by
  have he : ContDiff ℝ ∞ (freeze (spatialRhs κ e m u)) := by
    rw [rhs_rate κ e m hκ u hu hp hn h]
    exact tangent_rate_smooth _ (tangent_euler_smooth _ _ _ _ (frozen_fields_regular _ hu hp hn))
  have hin : ContDiff ℝ ∞ (fun x : Spatial => ((0:ℝ),x)) :=
    contDiff_const.prodMk contDiff_id
  have tout := he.comp hin
  exact tout

theorem wrapped_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Spatial → E) (hu : Differentiable ℝ u)
    (per : ∀ x y, wrap x = wrap y → u x = u y)
    (x y : Spatial) (h : wrap x = wrap y) : fderiv ℝ u x = fderiv ℝ u y := by
  have add (a b : Spatial) : wrap (a+b) = wrap a + wrap b := by
    funext i
    simp [wrap,add_div]
  have eq : (fun z => u (x+z)) = (fun z => u (y+z)) := by
    funext z
    exact per _ _ (by rw [add,add,h])
  have shift (a : Spatial) : HasFDerivAt (fun z => u (a+z)) (fderiv ℝ u a) 0 := by
    simpa [Function.comp_def] using
      (hu (a+0)).hasFDerivAt.comp (0:Spatial) ((hasFDerivAt_id (0:Spatial)).const_add a)
  have hx := shift x
  rw [eq] at hx
  exact hx.unique (shift y)

theorem rhs_wrap (κ e m : ℝ) (u : Spatial → State) (hu : Differentiable ℝ u)
    (per : ∀ x y, wrap x = wrap y → u x = u y) :
    ∀ x y, wrap x = wrap y → spatialRhs κ e m u x = spatialRhs κ e m u y := by
  intro x y hw
  simp only [spatialRhs,per x y hw,wrapped_fderiv u hu per x y hw]

theorem rhs_periodic (κ e m : ℝ) (_hκ : κ ≠ 0) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (_hp : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (_hn : ∀ x, 0 < N (rebuild (u x)).1.1) (_h : Compatible (freeze u))
    (per : ∀ x y, wrap x = wrap y → u x = u y) :
    ∀ x y, wrap x = wrap y → spatialRhs κ e m u x = spatialRhs κ e m u y := by
  exact rhs_wrap κ e m u (hu.differentiable (by simp)) per

theorem frozen_periodic (u : Spatial → State) (per : ∀ x y, wrap x = wrap y → u x = u y) :
    FieldPeriodic (freeze u) := by
  intro t x y h
  apply per
  funext i
  obtain ⟨k,hk⟩ := h i
  have eq : x i / (2*π) = y i / (2*π) + k • (1:ℝ) := by
    rw [hk,add_div,mul_div_cancel_right₀ _ (show (2:ℝ)*π≠0 by positivity),zsmul_eq_mul,mul_one]
  unfold wrap
  rw [eq,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,add_zero]

theorem frozen_fields_periodic (u : Spatial → State)
    (per : ∀ x y, wrap x = wrap y → u x = u y) : PeriodicFields (fields (freeze u)) :=
  fields_periodic _ (frozen_periodic u per)

#print axioms frozen_fields_periodic
#print axioms rhs_wrap

#print axioms tangent_euler_smooth
#print axioms tangent_rate_smooth
#print axioms rhs_smooth
#print axioms wrapped_fderiv
#print axioms rhs_periodic
end EMKG.Uniform.Torus.Family
