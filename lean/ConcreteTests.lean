import DerivativeSpace
import PhysicalTangentReadout
import SubspacePhysical

/-! Explicit sampling on the active Fourier modes. The estimates below
are the outstanding sampling and projection estimates, not hypotheses
that the finite dynamics represent a separately chosen nonlinear map. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Series
open Full.PositiveStep Set Relative TimeRef Repair.JetVariation
open Physical (q)
open GravityEquation (canonical fields)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α D : Type} [Fintype α] {b : Module.Basis α ℝ State} {s n N m : ℕ}
  {κ e μ t H Q c C a A r ρ k : ℝ} {y : ℕ → SpaceN α m}
  {f : Fields} {K : Set D} {Z : D × ProfilePoint → Jet}
  {V : D × ProfilePoint → CanonicalPoint} {R : ℝ × (D × ProfilePoint) → CanonicalPoint}

def polyCanonical (b : Module.Basis α ℝ State) (s : ℕ) {m : ℕ} :
    SpaceN α m →ₗ[ℝ] (Spatial → CanonicalPoint) where
  toFun z := canonical ∘ poly b s z
  map_add' u v := by
    rw [← reconstruct_input,← reconstruct_input,← reconstruct_input,reconstruct_add]
    rfl
  map_smul' a u := by
    rw [← reconstruct_input,← reconstruct_input,reconstruct_smul]
    rfl

def samplePoly (b : Module.Basis α ℝ State) (s n : ℕ) {m : ℕ} :
    SpaceN α m →ₗ[ℝ] Phase (Grid n) :=
  (sliceSampler n).comp (polyCanonical b s)

theorem samplePoly_eq (b : Module.Basis α ℝ State) (s n : ℕ) (u : SpaceN α m) :
    samplePoly b s n u = sliceSampler n (canonical ∘ poly b s u) := rfl

structure ConcreteTests (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ t H Q r : ℝ)
    (f : Fields) (K : Set D) (Z : D × ProfilePoint → Jet)
    (V : D × ProfilePoint → CanonicalPoint) (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (n N m : ℕ) (k : ℝ) (y : ℕ → SpaceN α m) : Prop where
  bound : ∀ i w, w ∈ derivativeSpace b m →
    ‖J (moves n) (spacing n) i (samplePoly b (s+2) n w)‖ ≤ H*‖w‖
  node : ∀ j ≤ N, ∀ i, ‖J (moves n) (spacing n) i
    (samplePoly b (s+2) n (y j)-samplePhase f n (j*k))‖ ≤ H*(m:ℝ)⁻¹
  stage : ∀ j < N, ∀ w ∈ derivativeSpace b m, ‖w-avg (y j) (y (j+1))‖ ≤ r →
    (∃ d ∈ K, EncodesSlice κ e μ t Z V R d (fields (freeze (poly b (s+2) w)))) ∧
    ∀ i, ‖J (moves n) (spacing n) i (samplePoly b (s+2) n
      (projectReal b m (fun d => taper m d * wt (s+2) d) (spatialRhs κ e μ (poly b (s+2) w))) -
      sliceSampler n (canonical ∘ spatialRhs κ e μ (poly b (s+2) w)))‖ ≤ Q*(m:ℝ)⁻¹

#print axioms samplePoly_eq
#print axioms ConcreteTests
end EMKG.Uniform.Torus.Family
