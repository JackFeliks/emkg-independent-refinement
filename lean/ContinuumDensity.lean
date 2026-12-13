import ContinuumBase

/-! Continuum gauge-fixed first-order density in real component notation.
The ambient coordinate list also has two auxiliary slots, ignored by the
continuum function. No lattice quotient enters its definition. -/
noncomputable section
namespace EMKG.Full
open Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

def spatialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SpaceTime → F) (z : SpaceTime) (i : Axis) := fderiv ℝ f z (direction i)

def fieldJet (f : Fields) (z : SpaceTime) : OJet :=
  ((f.X z, f.P z, spatialD f.X z, 0), (f.φ z, f.p z),
   (fun i => f.A i z, fun i => f.E i z), (0, spatialD f.φ z),
   fun i j => spatialD (f.A j) z i - spatialD (f.A i) z j)

def chargedD (e a : ℝ) (φ d : Plane) : Plane :=
  (d.1 - (e*a)*φ.2, d.2 + (e*a)*φ.1)

def continuumDensity (κ e μ : ℝ) (j : OJet) : ℝ :=
  let X := j.1.1
  let P := j.1.2.1
  let Y := j.1.2.2.1
  let φ := j.2.1.1
  let p := j.2.1.2
  let E := j.2.2.1.2
  let B := j.2.2.2.2
  let w := fun i => chargedD e (j.2.2.1.1 i) φ (j.2.2.2.1.2 i)
  kinetic κ X P + curvature κ X Y + transport X P Y + driver κ X P Y +
    (N X * (((∑ i, ∑ k, q X i k * E i * E k) + dot p p) / (2 * vol X) +
       vol X / 4 * (∑ i, ∑ j, ∑ k, ∑ l, inv X i k * inv X j l * B i j * B k l) +
       vol X / 2 * ((∑ i, ∑ j, inv X i j * dot (w i) (w j)) + μ ^ 2 * dot φ φ)) +
      ∑ i, shift X i * ((∑ j, E j * B i j) + dot p (w i)))

/-- The zero-length strain vanishes and each translated scalar equals the
vertex value. These substitutions must precede differentiation. -/
def identify : OJet →L[ℝ] OJet := bounded {
  toFun := fun j => ((j.1.1,j.1.2.1,j.1.2.2.1,0), j.2.1, j.2.2.1,
    (fun _ => j.2.1.1,j.2.2.2.1.2),j.2.2.2.2)
  map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]; rfl
  map_smul' := by intro r x; simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
    RingHom.id_apply, smul_zero]; rfl }

theorem charged_zero (e a : ℝ) (u d : Plane) :
    MatterLift.scalarReadout e 0 a u d = chargedD e a u d := by
  simp [MatterLift.scalarReadout, chargedD, dslope_same, Real.deriv_sin, Real.deriv_cos,
    sub_eq_add_neg]

theorem magnetic_zero (e b : ℝ) : MatterLift.magneticReadout e 0 b = b := by
  simp [MatterLift.magneticReadout, dslope_same, Real.deriv_sin]

theorem density_zero (κ e μ : ℝ) :
    continuumDensity κ e μ = oDensity κ e μ 0 ∘ identify := by
  have hr (X : V) : repair κ X 0 = 0 := by
    simp [repair, L, q, N, shift]
  funext j
  change _ = oDensity κ e μ 0 ((j.1.1,j.1.2.1,j.1.2.2.1,0), j.2.1, j.2.2.1,
    (fun _ => j.2.1.1,j.2.2.2.1.2),j.2.2.2.2)
  simp only [oDensity, continuumDensity, gravity, MatterLift.orientedEnergy,
    charged_zero, magnetic_zero, hr, add_zero]

theorem slice_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : SignedPoint → F} (hg : ContDiff ℝ ∞ g) (z w : SpaceTime) :
    fderiv ℝ g (0,z) (0,w) = fderiv ℝ (fun x => g (0,x)) z w := by
  let L : SpaceTime →L[ℝ] SignedPoint :=
    (0 : SpaceTime →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ SpaceTime)
  have he : HasFDerivAt (fun x : SpaceTime => ((0:ℝ),x)) L z :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have d := ((hg.differentiable (by simp) _).hasFDerivAt.comp z he).fderiv
  exact congrArg (fun l : SpaceTime →L[ℝ] F => l w) d.symm

theorem raw_curl_zero {f : SpaceTime → ℝ} (hf : ContDiff ℝ ∞ f)
    (z : SpaceTime) (i j : Axis) :
    signedQuotient (edgeAverage f (direction j)) (0,direction i) (0,0,z) =
      spatialD f z i := by
  rw [signedQuotient_zero, slice_derivative (edgeAverage_smooth hf _)]
  simp only [edgeAverage_zero, spatialD]

theorem observation_zero (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    oProfile f (0,z) = identify (fieldJet f z) := by
  rcases z with ⟨t,x⟩
  simp only [oProfile, gravityProfile_zero, edgeAverage_zero, zero_div, zero_smul,
    add_zero, signedQuotient_zero, slice_derivative (edgeAverage_smooth (hf.A _) _)]
  rfl

#print axioms density_zero
#print axioms observation_zero
end EMKG.Full
