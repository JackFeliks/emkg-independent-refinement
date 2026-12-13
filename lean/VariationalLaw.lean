import ContinuumIntegral
import EulerRegularity
import TestVariation
import TestDuality
import PeriodicZero

/-! Continuum Hamilton equations stated only by means of the first variation
of the integrated continuum density. Smooth periodic testing is unrestricted
in all six fields. -/
noncomputable section
namespace EMKG.Full
open Set
open scoped ContDiff
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

def continuumH (κ e μ : ℝ) (f : Fields) : ℝ → ℝ :=
  spatialIntegral (fun z => continuumDensity κ e μ (fieldJet f z))

def VariationalLaw (κ e μ τ : ℝ) (f : Fields) : Prop :=
  ∀ t ∈ Icc 0 τ, ∀ u : Fields, ContDiff ℝ ∞ (fieldValue u) → PeriodicFields u →
    HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb f u r) t)
      (spatialIntegral (fun z => pointOmega (timeField f z) (fieldValue u z)) t) 0

variable (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (hp : PeriodicFields f)
include hf hp

/-- Differentiate the integrated Hamiltonian, perform periodic spatial
integration by parts, and retain precisely the canonical volume pairing. -/
theorem continuum_euler_variation (u : Fields) (hu : ContDiff ℝ ∞ (fieldValue u))
    (hup : PeriodicFields u) (t : ℝ) :
    HasDerivAt (fun r : ℝ => continuumH κ e μ (perturb f u r) t)
      (spatialIntegral (fun z => pointOmega (euler (continuumFlux κ e μ f) z)
        (fieldValue u z)) t) 0 := by
  let g := continuumFlux κ e μ f
  have hg : ContDiff ℝ ∞ g := continuumFlux_smooth κ e μ f hf
  have pg : FieldPeriodic g := continuumFlux_periodic κ e μ f hf hp
  have hx : ContDiff ℝ ∞ u.X := hu.fst.fst
  have hφ : ContDiff ℝ ∞ u.φ := hu.snd.fst.snd
  have ha (i : Axis) : ContDiff ℝ ∞ (u.A i) := contDiff_pi.mp hu.snd.fst.fst i
  have work : (fun z => odot (g z) (fieldJet u z)) =
      (fun z => pointOmega (euler g z) (fieldValue u z) +
        ∑ i, spatialD (current g u i) z i) :=
    funext (euler_work hg u hx hφ ha)
  have he : spatialIntegral (fun z => odot (g z) (fieldJet u z)) t =
      spatialIntegral (fun z => pointOmega (euler g z) (fieldValue u z)) t := by
    rw [work]
    exact spatialIntegral_add_divergence
      (pointOmega_continuous (euler_smooth hg).continuous hu.continuous)
      (current g u) (current_smooth hg u hx hφ ha)
      (current_periodic pg u hup.X hup.φ hup.A) t
  change HasDerivAt _ (spatialIntegral (fun z => pointOmega (euler g z) (fieldValue u z)) t) _
  rw [← he]
  simp only [continuumH, spatialIntegral, fieldJet_perturb f u hf hu]
  exact continuum_variation κ e μ f u hf (testJet_continuous u hu) t

theorem variational_iff (τ : ℝ) :
    VariationalLaw κ e μ τ f ↔ ContinuumLaw κ e μ τ f := by
  constructor
  · intro law t ht x
    let r := continuumResidual κ e μ f
    let u := dualTest r
    have hr : ContDiff ℝ ∞ r := continuumResidual_smooth κ e μ f hf
    have pr : FieldPeriodic r := continuumResidual_periodic κ e μ f hf hp
    have hu : ContDiff ℝ ∞ (fieldValue u) := fieldValue_dual_smooth hr
    have pu : PeriodicFields u := dualTest_periodic pr
    have eq := (law t ht u hu pu).unique (continuum_euler_variation κ e μ f hf hp u hu pu t)
    let L (z : SpaceTime) := pointOmega (r z) (fieldValue u z)
    have hc : Continuous L := pointOmega_continuous hr.continuous hu.continuous
    have hper : FieldPeriodic L := by
      intro b y w hy
      simp only [L, u, fieldValue, dualTest, pr b y w hy]
    have hz : spatialIntegral L t = 0 := by
      have h₁ := pointOmega_continuous (timeField_smooth f hf).continuous hu.continuous
      have h₂ := pointOmega_continuous
        (euler_smooth (continuumFlux_smooth κ e μ f hf)).continuous hu.continuous
      simp only [L, r, continuumResidual, pointOmega_sub_left]
      rw [spatialIntegral_sub h₁ h₂, eq, sub_self]
    exact sub_eq_zero.mp (dualTest_zero r (t,x)
      (periodic_integral_zero hc hper (dualTest_nonneg r) t hz x))
  · intro law t ht u hu pu
    have h := continuum_euler_variation κ e μ f hf hp u hu pu t
    simp only [spatialIntegral, law t ht]
    exact h

#print axioms continuum_euler_variation
#print axioms variational_iff
end EMKG.Full
