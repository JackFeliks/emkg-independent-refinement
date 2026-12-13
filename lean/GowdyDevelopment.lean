import GowdyLaw
import GowdyRicciTrace
import GowdyConstraints
import GowdySpacetimeADM
import GowdyFiniteData
import GowdyFourierMomentum

/-! Geometric, matter, canonical and lattice assertions for one development. -/
noncomputable section
namespace EMKG.Full.Geometry.Gowdy
open Physical Subsidiary Spacetime Real
open scoped Matrix Real ContDiff

structure Development {κ : ℝ} (e : ℝ) (d : Profile κ) : Prop where
  regular : RegularFields d.fields
  periodic : PeriodicFields d.fields
  inverseMetric : geometry d * inverse d = 1
  smoothMetric : smoothEnd (geometry d)
  inducedMetric : ∀ z (i j : Axis), geometry d z (some i) (some j) = q (d.fields.X z) i j
  mixedMetric : ∀ z (i : Axis), geometry d z none (some i) = 0
  timeMetric : ∀ z, geometry d z none none = -(N (d.fields.X z))^2 ∧ shift (d.fields.X z) = 0
  normal : ∀ z, 0 < unitNormal d z tI ∧ ∑ i, normalCovector d i z * unitNormal d z i = -1
  harmonic : ∀ i z, ∑ j, ∑ k, inverse d z j k * christoffel d j z i k = 0
  fieldEquations : ∀ z, (∀ a b, einsteinOf (geometry d) (inverse d) a b z =
      κ/2 * totalStress e 0 (inverse d) 0 d.φ 0 a b z) ∧
    (∀ j, maxwellSource (christoffel d) (inverse d) (faraday 0) j z = scalarCurrent e (inverse d) 0 d.φ 0 j z) ∧
    ChargedKGAt e 0 (christoffel d) (inverse d) 0 d.φ 0 z
  conjugate : ∀ z, d.fields.P z = initialMomentum κ (d.fields.X z) (geometricSecondForm d z)
  scalarMomentum : ∀ z, (d.fields.p z).1 = vol (d.fields.X z) * (dt d.φ z / N (d.fields.X z))
  constraints : ∀ z, scalarConstraint κ e 0 d.fields (geometricSecondForm d z) z = 0 ∧
    (∀ j, GaugeExample.vacuumMomentum d.fields.X (geometricSecondForm d) j z =
      κ/2 * (dt d.φ z / N (d.fields.X z))*spatialD d.φ z j) ∧ continuumGauss e d.fields z = 0
  energy : ∀ z, normalMatterEnergy e 0 d.fields z = -(totalStress e 0 (inverse d) 0 d.φ 0 tI tI z)
  curvature : ∀ z, 0 < curvatureForm (christoffel d) yI zI z yI zI
  variational : ∀ T, VariationalLaw κ e 0 T d.fields
  lattice : ∀ T ≥ 0, ∃ U : Region, ConstrainedConclusion U κ e 0 T d.fields

theorem profile_development {κ : ℝ} (d : Profile κ) (hk : κ ≠ 0) (e : ℝ) (he : e ≠ 0) :
    Development e d := by
  have K : geometricSecondForm d = d.secondForm := funext (geometric_second_form d)
  refine ⟨d.regular hk,d.periodic,inverse_exact (frame d),?_,fun z => (adm_metric d z).1,
    fun z => (adm_metric d z).2.1,fun z => (adm_metric d z).2.2,future_normal d,harmonic_coordinates d,
    field_equations d e,?_,?_,?_,?_,orbit_curvature_positive d,d.variational_law hk e,
    fun T hT => d.constrained_on_slab hk e T he hT⟩
  · intro i j
    simp only [geometry,metric4,diagTable]
    split_ifs <;> first | exact contDiff_const | exact smooth_rad | exact (d.smoothU.exp.pow 2) |
      exact ((smooth_rad.mul d.smoothU.exp).pow 2).neg
  · intro z; rw [K]; exact d.initial_momentum hk z
  · intro z
    change dt d.φ z = vol (config _ _)*(dt d.φ z / N (config _ _))
    rw [vol_config (d.m z) (rad z) (exp_pos _) (exp_pos _),N_config]
    field_simp [show d.m z ≠ 0 from (exp_pos _).ne',show rad z ≠ 0 from (exp_pos _).ne']
  · intro z
    rw [K]
    exact ⟨d.scalar_constraint hk e z,fun j => d.momentum_constraint hk j z,d.gauss_field e z⟩
  · intro z
    rw [d.matter_energy,scalar_energy]
    have m0 : d.m z ≠ 0 := (exp_pos _).ne'
    have r0 : rad z ≠ 0 := (exp_pos _).ne'
    field_simp

theorem explicit_curved_development (κ e : ℝ) (hk : 0 < κ) (he : e ≠ 0) :
    let d := modeProfile κ 1 1 0
    Development e d ∧
    (∀ x, 0 < normalMatterEnergy e 0 d.fields (0,x)) ∧
    normalMatterEnergy e 0 d.fields (0,0) = exp (-κ/2)/2 ∧
    normalMatterEnergy e 0 d.fields (0,fun _ => π/2) = 1/2 ∧
    ricciTrace d (0,0) < 0 ∧ 0 < ricciTrace d (0,fun _ => π/2) := by
  intro d
  obtain ⟨p,h0,h1,_⟩ := unit_mode_nonuniform κ e hk
  exact ⟨profile_development d hk.ne' e he,p,h0,h1,unit_mode_ricci_changes_sign κ hk⟩

theorem finite_data_development {N : ℕ} (d : FourierData N) (κ e C : ℝ)
    (hk : κ ≠ 0) (he : e ≠ 0)
    (balance : (∫ x in 0..2*π, d.initialRate x*deriv d.initialValue x)=0) :
    let w := d.profile κ C balance
    (∀ x : Spatial, fieldValue w.fields (0,x) = (d.data C balance).point κ (x 0)) ∧ Development e w :=
  ⟨d.profile_initial κ C balance,profile_development _ hk e he⟩

theorem finite_balanced_development {N : ℕ} (d : FourierData N) (κ e C : ℝ)
    (hk : κ ≠ 0) (he : e ≠ 0) (h : d.momentumCoefficient=0) :
    ∃ w : Profile κ, (∀ x : Spatial, fieldValue w.fields (0,x) =
      (d.data C (d.momentum_zero_iff.mpr h)).point κ (x 0)) ∧ Development e w :=
  ⟨_,finite_data_development d κ e C hk he (d.momentum_zero_iff.mpr h)⟩

#print axioms explicit_curved_development
#print axioms finite_data_development
end EMKG.Full.Geometry.Gowdy
