import ConcreteTests
import ProjectedReference

/-! The same double taper occurs in the sampled reference and in the
sampled physical velocity. Neither tail test refers to a solved orbit.
The tested stage centers are averages of projected exact endpoints. -/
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

def observedTail (b : Module.Basis α ℝ State) (n m : ℕ) (u : Spatial → State)
    (i : Grid n) : ℝ :=
  ‖J (moves n) (spacing n) i (sliceSampler n (canonical ∘ doubleFilter b m u) -
    sliceSampler n (canonical ∘ u))‖

theorem sample_project (b : Module.Basis α ℝ State) (s n m : ℕ) (u : Spatial → State) :
    samplePoly b s n (projectReal b m (fun d => taper m d * wt s d) u) =
      sliceSampler n (canonical ∘ doubleFilter b m u) := by
  rw [samplePoly_eq,projected_poly]

theorem sample_node_tail (b : Module.Basis α ℝ State) (s n m : ℕ)
    (f : Fields) (hf : RegularFields f) (k : ℝ) (j : ℕ) (i : Grid n) :
    ‖J (moves n) (spacing n) i (samplePoly b (s+2) n (exactNodes b s m f k j) -
      samplePhase f n (j*k))‖ =
      observedTail b n m (fun x => GravityEquation.state f (j*k,x)) i := by
  have eq : canonical ∘ (fun x => GravityEquation.state f (j*k,x)) = canonicalSlice f (j*k) := by
    funext x
    simp only [Function.comp_apply,canonical,GravityEquation.state,GravityEquation.unpack_pack]
    rfl
  unfold exactNodes projectedPath observedTail
  rw [sample_project,eq,sliceSampler_eq n f (j*k) hf]

structure TailTests (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ t H Q r : ℝ)
    (f : Fields) (K : Set D) (Z : D × ProfilePoint → Jet)
    (V : D × ProfilePoint → CanonicalPoint) (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (n N m : ℕ) (k : ℝ) : Prop where
  node : ∀ j ≤ N, ∀ i, observedTail b n m (fun x => GravityEquation.state f (j*k,x)) i ≤
    H*(m:ℝ)⁻¹
  stage : ∀ j < N, ∀ w ∈ derivativeSpace b m,
    ‖w-avg (exactNodes b s m f k j) (exactNodes b s m f k (j+1))‖ ≤ r →
    (∃ d ∈ K, EncodesSlice κ e μ t Z V R d (fields (freeze (poly b (s+2) w)))) ∧
    ∀ i, observedTail b n m (spatialRhs κ e μ (poly b (s+2) w)) i ≤ Q*(m:ℝ)⁻¹

theorem TailTests.concrete {H' : ℝ}
    (tests : TailTests b s κ e μ t H Q r f K Z V R n N m k)
    (hH : H ≤ H') (bound : ∀ i w, w ∈ derivativeSpace b m →
      ‖J (moves n) (spacing n) i (samplePoly b (s+2) n w)‖ ≤ H'*‖w‖)
    (hf : RegularFields f) :
    ConcreteTests b s κ e μ t H' Q r f K Z V R n N m k (exactNodes b s m f k) := by
  refine ⟨bound,?_,?_⟩
  · intro j hj i
    rw [sample_node_tail b s n m f hf]
    exact (tests.node j hj i).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  · intro j hj w hw h
    obtain ⟨enc,tail⟩ := tests.stage j hj w hw h
    refine ⟨enc,fun i => ?_⟩
    rw [sample_project]
    exact tail i

#print axioms sample_project
#print axioms sample_node_tail
#print axioms TailTests.concrete
end EMKG.Uniform.Torus.Family
