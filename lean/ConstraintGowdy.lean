import ConstraintBase
import GowdyDevelopment
import GowdySampleLimit

/-! Positive control on the plane-symmetric massless real scalar family.
Here the electromagnetic field vanishes, but scalar momentum flux need
not vanish. We evaluate the same canonical ADM constraints used for the
charged initial-data problem. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix Real ContDiff
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ : ℝ} (d : Gowdy.Profile κ)

theorem gowdy_matterMomentum (e : ℝ) (j : Axis) (z : SpaceTime) :
    matterMomentum e d.fields j z =
      Gowdy.dt d.φ z / (d.m z * Gowdy.rad z) * spatialD d.φ z j := by
  have E : spatialD d.fields.φ z j = (spatialD d.φ z j,0) := by
    rw [d.spatial_phi]
    by_cases h : j = 0
    · subst j
      rw [if_pos rfl]
      rfl
    · rw [if_neg h,d.inactivePhi z j h]
  unfold matterMomentum
  rw [E]
  simp [Gowdy.Profile.fields,chargedD,dot,Gowdy.vol_config (d.m z) (Gowdy.rad z) (Real.exp_pos _) (Real.exp_pos _)]
  ring

theorem gowdy_admK (hk : κ ≠ 0) : admK κ d.fields = d.secondForm :=
  funext fun z => admK_of_initial κ d.fields z (d.secondForm z) hk
    ((d.regular hk).det z) (d.second_symmetric z) (d.initial_momentum hk z)

theorem gowdy_constraints (hk : κ ≠ 0) (e : ℝ) (z : SpaceTime) :
    gravityZero κ e 0 d.fields z ∧ primaryZero d.fields z := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hamC,gowdy_admK d hk]
    exact d.scalar_constraint hk e z
  · intro j
    rw [momC,gowdy_admK d hk,d.momentum_constraint hk,gowdy_matterMomentum]
    ring
  · rw [primaryZero,d.initial_momentum hk,initialMomentum,N_packInitial,shift_packInitial]
    exact ⟨rfl,fun _ => rfl⟩

private theorem identically_flat {v : SpaceTime → ℝ} (hv : ∀ z, v z = 0) (n : ℕ) :
    Flat n v := by
  have E : v = 0 := funext hv
  have Z (k : ℕ) : D k (0 : SpaceTime → ℝ) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [D_succ,ih]; funext z; simp [dt,Pi.zero_def]
  intro k _ x
  rw [E,Z]
  rfl

theorem gowdy_flat (hk : κ ≠ 0) (e : ℝ) (n : ℕ) :
    Flat n (hamC κ e 0 d.fields) ∧ (∀ j, Flat n (momC κ e d.fields j)) ∧
    Flat n (fun z => N (d.fields.P z)) ∧
    (∀ j, Flat n (fun z => shift (d.fields.P z) j)) ∧ Flat n (continuumGauss e d.fields) :=
  ⟨identically_flat (fun z => (gowdy_constraints d hk e z).1.1) n,
   fun j => identically_flat (fun z => (gowdy_constraints d hk e z).1.2 j) n,
   identically_flat (fun z => (gowdy_constraints d hk e z).2.1) n,
   fun j => identically_flat (fun z => (gowdy_constraints d hk e z).2.2 j) n,
   identically_flat (d.gauss e) n⟩

theorem gowdy_mode_momentum (κ e : ℝ) :
    matterMomentum e (Gowdy.modeProfile κ 1 1 0).fields 0 (0,fun _ => π/4) =
      -Real.exp (-(κ/8))/2 := by
  let x : Spatial := fun _ => π/4
  let w := Gowdy.modeProfile κ 1 1 0
  have A := Gowdy.modeProfile_initial κ 1 1 0 x
  have B : spatialD w.φ (0,x) 0 = -1*Real.sin (x 0) := Gowdy.mode_initial_gradient κ 1 1 0 x
  rw [gowdy_matterMomentum,A.2.1,B,Gowdy.Profile.m,A.2.2]
  have C : (Real.cos (x 0))^2 = 1/2 := by
    rw [show x 0 = π/4 from rfl,Real.cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have S : Real.sin (x 0) = Real.cos (x 0) := by
    rw [show x 0 = π/4 from rfl,Real.sin_pi_div_four,Real.cos_pi_div_four]
  rw [C,S,show (0:ℝ) + κ/4*1*1*(1/2) = κ/8 by ring,Real.exp_neg]
  simp only [Gowdy.rad,Real.exp_zero,mul_one,one_mul]
  field_simp
  nlinarith

/-- The witness is a single family of fields. Its spacetime development,
Hamiltonian evolution and lattice approximation refer to those same fields. -/
structure GowdyControl {κ : ℝ} (e : ℝ) (w : Gowdy.Profile κ) : Prop where
  development : Gowdy.Development e w
  constraints : ∀ z, gravityZero κ e 0 w.fields z ∧ primaryZero w.fields z
  gauss : ∀ z, continuumGauss e w.fields z = 0
  flat : ∀ n : ℕ, Flat n (hamC κ e 0 w.fields) ∧ (∀ j, Flat n (momC κ e w.fields j)) ∧
    Flat n (fun z => N (w.fields.P z)) ∧
    (∀ j, Flat n (fun z => shift (w.fields.P z) j)) ∧ Flat n (continuumGauss e w.fields)
  evolution : ∀ T ≥ 0, VariationalLaw κ e 0 T w.fields ∧
    ∃ U : Region, Gowdy.SampledConclusion U κ e T w.fields

theorem gowdy_control (hk : κ ≠ 0) {e : ℝ} (he : e ≠ 0) : GowdyControl e d :=
  ⟨Gowdy.profile_development d hk e he,gowdy_constraints d hk e,d.gauss e, gowdy_flat d hk e,
    fun T hT => ⟨d.variational_law hk e T,d.sampled_limit hk e T he hT⟩⟩

/-- This example tests a nonzero momentum source and a nonconstant
energy density, as well as a sign change in the spacetime scalar curvature. -/
theorem gowdy_positive_control {κ e : ℝ} (hk : 0 < κ) (he : e ≠ 0) :
    let w := Gowdy.modeProfile κ 1 1 0
    GowdyControl e w ∧
    (∀ x, 0 < normalMatterEnergy e 0 w.fields (0,x)) ∧
    normalMatterEnergy e 0 w.fields (0,0) < normalMatterEnergy e 0 w.fields (0,fun _ => π/2) ∧
    (∀ t, 0 < normalMatterEnergy e 0 w.fields (t,fun _ => π/4)) ∧
    matterMomentum e w.fields 0 (0,fun _ => π/4) = -Real.exp (-(κ/8))/2 ∧
    matterMomentum e w.fields 0 (0,fun _ => π/4) < 0 ∧
    Gowdy.Spacetime.ricciTrace w (0,0) < 0 ∧ 0 < Gowdy.Spacetime.ricciTrace w (0,fun _ => π/2) := by
  intro w
  obtain ⟨P,_,_,V⟩ := Gowdy.unit_mode_nonuniform κ e hk
  refine ⟨gowdy_control w hk.ne' he,P,V,
    fun t => Gowdy.mode_energy_persists κ e 1 1 0 t (Or.inl one_ne_zero),
    gowdy_mode_momentum κ e,?_,Gowdy.Spacetime.unit_mode_ricci_changes_sign κ hk⟩
  rw [gowdy_mode_momentum]
  linarith [Real.exp_pos (-(κ/8))]

#print axioms gowdy_constraints
#print axioms gowdy_flat
#print axioms gowdy_positive_control
end EMKG.Full.Geometry.Charged.Jets
