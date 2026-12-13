import DerivativeSpace
import FlowCoeff
import PhysicalTangentReadout
import CanonicalVelocity
import SubspacePhysical
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open GravityEquation (Compatible)
open PositiveStep (canonicalSlice)

def projectedPath (b : Module.Basis α ℝ State) (s n : ℕ) (f : Fields) (t : ℝ) :=
  projectReal b n (fun d => taper n d * wt s d) (fun x => GravityEquation.state f (t,x))

theorem projected_mem (b : Module.Basis α ℝ State) (s n : ℕ) (f : Fields)
    (hf : RegularFields f) (pf : PeriodicFields f) (t : ℝ) :
    projectedPath b s n f t ∈ derivativeSpace b n :=
  project_mem b n _ (by intro d; simp [taper,wt]) _ (slice_smooth f hf t)
    (slice_wrap f hf pf t) (slice_compatible f hf t)

theorem flow_project (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ)
    {z : SpaceN α n} (hz : z ∈ derivativeSpace b n)
    (hp : ∀ x, (q (trial b s z x).1.1).PosDef) (hn : ∀ x, 0 < N (trial b s z x).1.1) :
    flow b κ e m s z = projectReal b n (fun d => taper n d * wt s d)
      (spatialRhs κ e m (poly b s z)) := by
  exact PiLp.ext fun k => PiLp.ext fun i => flow_coeff b κ e m s z (mem_input s hz).1 hp hn k i

theorem flow_mem (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (hκ : κ ≠ 0)
    {z : SpaceN α n} (hz : z ∈ derivativeSpace b n)
    (hp : ∀ x, (q (trial b s z x).1.1).PosDef) (hn : ∀ x, 0 < N (trial b s z x).1.1) :
    flow b κ e m s z ∈ derivativeSpace b n := by
  have hc := (mem_input s hz).2
  have hu := poly_smooth b s z
  rw [flow_project b κ e m s hz hp hn]
  exact project_mem b n _ (by intro d; simp [taper,wt]) _
    (rhs_smooth κ e m hκ _ hu hp hn hc)
    (rhs_periodic κ e m hκ _ hu hp hn hc (poly_periodic b s z))
    (rhs_compatible κ e m hκ _ hu hp hn hc)

theorem derivative_tangent (b : Module.Basis α ℝ State) (s : ℕ) (κ e m : ℝ) (hκ : κ ≠ 0) :
    ChartTangent b s κ e m (derivativeSpace b) :=
  fun _ _ _ hz hp hn => flow_mem b κ e m (s+2) hκ hz hp hn

theorem flow_hamiltonian (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (hκ : κ ≠ 0)
    {z : SpaceN α n} (hz : z ∈ derivativeSpace b n)
    (hp : ∀ x, (q (trial b s z x).1.1).PosDef) (hn : ∀ x, 0 < N (trial b s z x).1.1) :
    ∃ g : Fields, RegularFields g ∧ PeriodicFields g ∧
      GravityEquation.state g = freeze (poly b s z) ∧
      (∀ t, flow b κ e m s z = canonicalProject b n (fun d => taper n d * wt s d)
        (fun x => euler (continuumFlux κ e m g) (t,x))) := by
  have hc := (mem_input s hz).2
  have hu := poly_smooth b s z
  let g := GravityEquation.fields (freeze (poly b s z))
  refine ⟨g,frozen_fields_regular _ hu hp hn,frozen_fields_periodic _ (poly_periodic b s z),
    GravityEquation.state_fields _ hc,fun t => ?_⟩
  rw [flow_project b κ e m s hz hp hn]
  have eq : (fun x => euler (continuumFlux κ e m g) (t,x)) =
      (fun x => GravityEquation.canonical (spatialRhs κ e m (poly b s z) x)) :=
    funext fun x => (rhs_canonical κ e m hκ _ hu hp hn hc (t,x)).symm
  rw [eq]
  exact (canonicalProject_state b n _ _ (rhs_smooth κ e m hκ _ hu hp hn hc)
    (rhs_compatible κ e m hκ _ hu hp hn hc)).symm

#print axioms projected_mem
#print axioms flow_project
#print axioms flow_mem
#print axioms derivative_tangent
#print axioms flow_hamiltonian
end Family
end EMKG.Uniform.Torus
