import SampledStep
import SignedCanonical
import ZeroLength

/-! Physical spatial test at one auxiliary torus slice. A signed profile
of the continuum Euler operator uses the same fixed edge centers as the
finite Hamiltonian. This calculation does not assume that the auxiliary
fields solve the continuum equations as functions of time. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Relative Repair.JetVariation
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- Convert strong Euler components into the six slots of the sampler.
These are velocity fields, with no physical positivity asserted for them. -/
def asFields (v : SpaceTime → CanonicalPoint) : Fields :=
  ⟨fun z => (v z).1.1, fun z => (v z).1.2, fun i z => (v z).2.1.1 i,
   fun z => (v z).2.1.2, fun i z => (v z).2.2.1 i, fun z => (v z).2.2.2⟩

/-- The auxiliary signed length affects the link average only.
The physical edge midpoint remains fixed. -/
def velocityProfile (v : SpaceTime → CanonicalPoint) (p : ℝ × ProfilePoint) : CanonicalPoint :=
  let z := (p.2.1,p.2.2.2)
  let mid := fun i => z + (p.2.2.1 / 2) • direction i
  ((v z).1,
   (fun i => centeredAverage (fun a => (v a).2.1.1 i) (direction i) (p.1,mid i),
    (v z).2.1.2),
   (fun i => (v (mid i)).2.2.1 i, (v z).2.2.2))

def observeProfile (n : ℕ) (t : ℝ) (i : Grid n)
    (g : ℝ × ProfilePoint → CanonicalPoint) (s : ℝ) : Jet :=
  J (moves n) (spacing n) i (fromSites (fun x => g (s,sampleAt n t x)))

theorem observe_mean (n : ℕ) (t : ℝ) (i : Grid n) (g : ℝ × ProfilePoint → CanonicalPoint) :
    J (moves n) (spacing n) i (fromSites (fun x => signedMean (spacing n) g (sampleAt n t x))) =
    (2:ℝ)⁻¹ • (observeProfile n t i g (spacing n) + observeProfile n t i g (-(spacing n))) := by
  change J (moves n) (spacing n) i ((2:ℝ)⁻¹ •
    (fromSites (fun x => g (spacing n,sampleAt n t x)) +
     fromSites (fun x => g (-(spacing n),sampleAt n t x)))) = _
  rw [map_smul,map_add]
  rfl

theorem physical_mean (v : SpaceTime → CanonicalPoint) (n : ℕ) (t : ℝ) :
    fromSites (fun x => signedMean (spacing n) (velocityProfile v) (sampleAt n t x)) =
    samplePhase (asFields v) n t := by
  have even (p : ProfilePoint) :
      velocityProfile v (-(spacing n),p) = velocityProfile v (spacing n,p) := by
    simp only [velocityProfile,centeredAverage_even]
  have mean (p : ProfilePoint) :
      signedMean (spacing n) (velocityProfile v) p = velocityProfile v (spacing n,p) := by
    rw [signedMean,even,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [mean,velocityProfile,fromSites,sampleAt,samplePhase,asFields,
    centeredAverage_eq,add_sub_cancel_right]

theorem physical_zero (κ e μ : ℝ) (f : Fields) (hf : RegularFields f)
    (n : ℕ) (t : ℝ) (i : Grid n) :
    observeProfile n t i (velocityProfile (euler (continuumFlux κ e μ f))) 0 =
    observeProfile n t i (hamiltonianVelocity κ e μ f) 0 := by
  have eq (x : Grid n) :
      velocityProfile (euler (continuumFlux κ e μ f)) (0,sampleAt n t x) =
      hamiltonianVelocity κ e μ f (0,sampleAt n t x) := by
    rw [sampleAt,hamiltonianVelocity_zero κ e μ f hf]
    simp only [velocityProfile,stagger,centeredAverage_zero]
  simp only [observeProfile,eq]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatial consistency test using a physical smooth periodic slice.
All signed profiles are fixed by the fields. The only discrepancy supplied
is between the auxiliary field velocity and the sampled continuum Euler
velocity. There is no input comparison to the lattice velocity. -/
def SliceTest (n : ℕ) (κ e μ L A B Q : ℝ)
    (S : E →ₗ[ℝ] Phase (Grid n)) (F : E → E) (w : E) : Prop :=
  ∃ (f : Fields) (t : ℝ), RegularFields f ∧ PeriodicFields f ∧
    S w = samplePhase f n t ∧
    ReferenceBounds (moves n) (2*spacing n)⁻¹
      (readout (moves n) (spacing n) κ (fun _ => S w) 0) L ∧
    ∀ i, let v := euler (continuumFlux κ e μ f)
         let d := observeProfile n t i (velocityProfile v)
         SignedSecond (spacing n) A d ∧
         SignedSecond (spacing n) B (observeProfile n t i (hamiltonianVelocity κ e μ f)) ∧
         ‖d 0‖ ≤ L ∧
         ‖J (moves n) (spacing n) i (S (F w) - samplePhase (asFields v) n t)‖ ≤ Q*(spacing n)^2

variable {n : ℕ} {κ e μ L A B Q : ℝ} {S : E →ₗ[ℝ] Phase (Grid n)} {F : E → E} {w : E}

theorem slice_spatial_test (he : e ≠ 0) (hh : spacing n ≤ 1) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (test : SliceTest n κ e μ L A B Q S F w) :
    SpatialTest (moves n) (spacing n) κ e μ (L+A+Q) (A+B+Q) S F w := by
  apply signed_spatial_test (h:=spacing n) (Repair.ProductWords.step_pos _).le hh ha hq
  obtain ⟨f,t,hf,hp,ident,ref,data⟩ := test
  have can := signed_canonical κ e μ f hf hp he n t
  rw [← ident] at can
  refine ⟨_,can,ref,?_⟩
  intro i
  obtain ⟨sd,sv,base,err⟩ := data i
  refine ⟨_,_,sd,sv,physical_zero κ e μ f hf n t i,base,?_,observe_mean n t i _⟩
  rw [← observe_mean,physical_mean,← map_sub]
  exact err

#print axioms observe_mean
#print axioms physical_mean
#print axioms physical_zero
#print axioms SliceTest
#print axioms slice_spatial_test
end EMKG.Full.PositiveStep
