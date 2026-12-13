import GravityEquationCompatibility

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

/-! Equality of the gravitational time derivative with a local source and
the sum of the three symmetrizable principal operators. No hypothesis
about differentiated constraints or the curl of derivatives is needed. -/

theorem spatial_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : SpaceTime → F} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {t : ℝ} (eq : ∀ x : Spatial, u (t,x) = v (t,x)) (x : Spatial) (i : I) :
    spatialD u (t,x) i = spatialD v (t,x) i := by
  let a := fun s : ℝ => (t,x) + s • direction i
  have ha : HasDerivAt a (direction i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (direction i)).const_add (t,x)
  have he : u ∘ a = v ∘ a := by
    funext s
    simp only [Function.comp_apply,a,direction,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
    exact eq _
  have du := (hu.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha
    (by simp [a])
  have dv := (hv.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha
    (by simp [a])
  rw [he] at du
  exact du.unique dv

theorem evolved (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (law : ContinuumLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Spatial) :
    fderiv ℝ (observed f) (t,x) timeAxis =
      kinematics (euler (continuumFlux κ e μ f)) (t,x) := by
  rw [time_kinematics f hf]
  have h : ContDiff ℝ ∞ (fun w => (timeField f w).1.1) :=
    (contDiff_infty_iff_fderiv.mp hf.X).2.clm_apply contDiff_const
  have g : ContDiff ℝ ∞ (fun w => (euler (continuumFlux κ e μ f) w).1.1) :=
    (continuumFlux_smooth κ e μ f hf).fst.snd.fst
  refine Prod.ext (congrArg (fun y : CanonicalPoint => y.1.2) (law t ht x)) ?_
  funext i
  exact spatial_slice h g (fun y => congrArg (fun w : CanonicalPoint => w.1.1)
    (law t ht y)) x i

theorem continuum_gravity (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (law : ContinuumLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Spatial)
    (hκ : κ ≠ 0) (hp : (q (f.X (t,x))).PosDef) :
    fderiv ℝ (observed f) (t,x) timeAxis = source κ e μ (fieldJet f (t,x)) +
      ∑ i, GravitySymbol.principal κ (f.X (t,x)) (axis i) (spatialD (observed f) (t,x) i) := by
  rw [evolved κ e μ τ f hf law t ht,canonical_gravity κ e μ f hf _ hκ hp]

theorem continuum_configuration (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (law : ContinuumLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Spatial) :
    fderiv ℝ f.X (t,x) timeAxis =
      velocity (coeff κ) (f.X (t,x)) (f.P (t,x)) (spatialD f.X (t,x)) := by
  have h : fderiv ℝ f.X (t,x) timeAxis =
      (represent (grad (continuumDensity κ e μ) (fieldJet f (t,x)))).1.2.1 :=
    congrArg (fun y : CanonicalPoint => y.1.1) (law t ht x)
  refine h.trans ?_
  apply ext_inner_left ℝ
  intro v
  refine (testP _ v).trans ?_
  exact (gradient_fast κ e μ (fieldJet f (t,x)) ⟨hf.det _,hf.lapse _⟩ (v,0)).trans
    (test_velocity κ (f.X (t,x)) (f.P (t,x),spatialD f.X (t,x)) v (hf.det _) (hf.lapse _)).symm

#print axioms spatial_slice
#print axioms evolved
#print axioms continuum_gravity
#print axioms continuum_configuration
end EMKG.Full.GravityEquation
