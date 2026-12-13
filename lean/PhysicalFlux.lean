import OrientedGradient
import EulerLaw
import OutputPeriodicity

/-! The grid and continuum gradients are taken from distinct densities.
The equality at zero is a chain rule with the transpose of the coincidence
map. In particular the translated-scalar partials return to the vertex. -/
noncomputable section
namespace EMKG.Full
open Physical Set
open scoped ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000

def physicalFlux (κ e μ : ℝ) (f : Fields) (a : SignedPoint) : OJet :=
  oGrad κ e μ a.1 (oProfile f a)

def continuumFlux (κ e μ : ℝ) (f : Fields) (z : SpaceTime) : OJet :=
  represent (fderiv ℝ (continuumDensity κ e μ) (fieldJet f z))

/-- The continuum strong canonical equations on the prescribed time slab.
No grid, step length, averaging or consistency condition occurs here. -/
def ContinuumLaw (κ e μ τ : ℝ) (f : Fields) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ x : Spatial, timeField f (t,x) = euler (continuumFlux κ e μ f) (t,x)

def hamiltonianVelocity (κ e μ : ℝ) (f : Fields) :=
  signedVelocity (physicalFlux κ e μ f)

variable (κ e μ : ℝ) (f : Fields) (hf : RegularFields f)

include hf in
theorem physicalFlux_smooth : ContDiff ℝ ∞ (physicalFlux κ e μ f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  have H := (oGrad_smooth κ e μ (a.1,oProfile f a) (hf.det a.2) (hf.lapse a.2)).comp a
    (f := fun b : SignedPoint => (b.1,oProfile f b))
    (contDiffAt_fst.prodMk (oProfile_smooth f hf).contDiffAt)
  exact H

include hf in
theorem physicalFlux_periodic (hp : PeriodicFields f) (s : ℝ) :
    FieldPeriodic (fun z => physicalFlux κ e μ f (s,z)) := by
  intro t x y hxy
  exact congrArg (oGrad κ e μ s) (oProfile_periodic f hf hp s t x y hxy)

include hf in
theorem continuumDensity_smooth (z : SpaceTime) :
    ContDiffAt ℝ ∞ (continuumDensity κ e μ) (fieldJet f z) := by
  rw [density_zero]
  exact (oDensity_smooth κ e μ 0 _ (hf.det z) (hf.lapse z)).comp _
    identify.contDiff.contDiffAt

private theorem pull_chain {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (l : A →L[ℝ] A) (d : A → ℝ) (x v : A) (h : ContDiffAt ℝ ∞ d (l x)) :
    fderiv ℝ (d ∘ l) x v = fderiv ℝ d (l x) (l v) := by
  rw [((h.differentiableAt (by simp)).hasFDerivAt.comp x l.hasFDerivAt).fderiv]
  rfl

include hf in
theorem continuumFlux_eq (z : SpaceTime) :
    continuumFlux κ e μ f z = identifyT (physicalFlux κ e μ f (0,z)) := by
  apply odot_ext
  intro u
  rw [continuumFlux, represent_pair, identify_adjoint, physicalFlux,
    observation_zero f hf, oGrad_pair, density_zero]
  have h := oDensity_smooth κ e μ 0 (identify (fieldJet f z)) (hf.det z) (hf.lapse z)
  exact pull_chain identify _ _ _ h

include hf in
theorem continuumFlux_smooth : ContDiff ℝ ∞ (continuumFlux κ e μ f) := by
  rw [show continuumFlux κ e μ f = identifyT ∘ (fun z => physicalFlux κ e μ f (0,z))
    from funext (continuumFlux_eq κ e μ f hf)]
  exact identifyT.contDiff.comp ((physicalFlux_smooth κ e μ f hf).comp
    (contDiff_const.prodMk contDiff_id))

include hf in
theorem continuumFlux_periodic (hp : PeriodicFields f) :
    FieldPeriodic (continuumFlux κ e μ f) := by
  intro t x y hxy
  rw [continuumFlux_eq κ e μ f hf,continuumFlux_eq κ e μ f hf]
  exact congrArg identifyT (physicalFlux_periodic κ e μ f hf hp 0 t x y hxy)

include hf in
theorem hamiltonianVelocity_smooth : ContDiff ℝ ∞ (hamiltonianVelocity κ e μ f) :=
  signedVelocity_smooth (physicalFlux_smooth κ e μ f hf)

include hf in
theorem hamiltonianVelocity_periodic (hp : PeriodicFields f) (s : ℝ) :
    PeriodicBox (fun p => hamiltonianVelocity κ e μ f (s,p)) :=
  signedVelocity_periodic (physicalFlux_smooth κ e μ f hf)
    (physicalFlux_periodic κ e μ f hf hp) s

#print axioms continuumFlux_eq
#print axioms physicalFlux_smooth
#print axioms hamiltonianVelocity_smooth
end EMKG.Full
