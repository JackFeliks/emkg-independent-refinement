import BandSynthesis
import PhysicalFilter
import PhysicalTangentClosure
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

/-- The same real subspace works for every Sobolev index. The test with
a = 1 includes the modes where the input taper vanishes. -/
def derivativeSpace (b : Module.Basis α ℝ State) (n : ℕ) :
    Submodule ℝ (SpaceN α n) where
  carrier := {z | ∀ a : Freq → ℝ, (∀ d, a (-d) = a d) →
    (∀ i x, (four a z i x).im = 0) ∧ Compatible (freeze (reconstruct b a z))}
  zero_mem' := by
    intro a _
    have hz : reconstruct b a (0 : SpaceN α n) = 0 := by
      funext x
      simp [reconstruct,four]
    rw [hz]
    exact ⟨by intros; simp [four], compatible_zero⟩
  add_mem' := by
    intro u v hu hv a ha
    obtain ⟨ru,cu⟩ := hu a ha
    obtain ⟨rv,cv⟩ := hv a ha
    rw [reconstruct_add]
    refine ⟨fun i x => ?_,compatible_add _ _ (reconstruct_smooth b a u)
      (reconstruct_smooth b a v) cu cv⟩
    rw [four_add,Complex.add_im,ru,rv,add_zero]
  smul_mem' := by
    intro r u hu a ha
    obtain ⟨ru,cu⟩ := hu a ha
    rw [reconstruct_smul]
    refine ⟨fun i x => ?_,compatible_smul r _ (reconstruct_smooth b a u) cu⟩
    rw [four_smul,Complex.smul_im,ru,smul_zero]

theorem project_mem (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (he : ∀ d, p (-d) = p d) (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (per : ∀ x y, wrap x = wrap y → u x = u y) (h : Compatible (freeze u)) :
    projectReal b n p u ∈ derivativeSpace b n := by
  intro a ha
  have hw (d : Freq) : a (-d)*p (-d) = a d*p d := by rw [he,ha]
  constructor
  · intro i x
    rw [four_project]
    exact truncateReal_im n (fun d => a d*p d) hw (fun z => b.coord i (u z)) x
  · unfold reconstruct
    simp only [four_project]
    exact truncate_compatible b n (fun d => a d*p d) u hu per h

theorem mem_input (s : ℕ) {z : SpaceN α n} (hz : z ∈ derivativeSpace b n) :
    isReal s z ∧ Compatible (freeze (poly b s z)) := by
  obtain ⟨hr,h⟩ := hz (inputWeight s n) (input_even s n)
  rw [reconstruct_input] at h
  exact ⟨fun i x => by rw [← four_input]; exact hr i x,h⟩

theorem mem_unfiltered (s : ℕ) {z : SpaceN α n} (hz : z ∈ derivativeSpace b n) :
    Compatible (freeze (reconstruct b (fun d => (wt s d)⁻¹) z)) :=
  (hz _ (by intro d; simp [wt])).2

#print axioms project_mem
#print axioms mem_input
#print axioms mem_unfiltered
end Family
end EMKG.Uniform.Torus
