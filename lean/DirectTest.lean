import DirectResidual
import DirectSpeed

/-! A one-state test with only an observed reference bound and a bound
on the second signed length derivative of the physical discrepancy. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α : Type} [Fintype α]

open Family
theorem direct_test (b : Module.Basis α ℝ State) (κ e μ t L P Q V : ℝ)
    (s n m : ℕ) (w : SpaceN α m) (hκ : κ ≠ 0) (he : e ≠ 0)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (ht : 0 ≤ t) (hh : spacing n ≤ 1) (cut : (m:ℝ)⁻¹ ≤ (spacing n)^2)
    (hw : w ∈ derivativeSpace b m)
    (hp : ∀ x, (Physical.q (trial b (s+2) w x).1.1).PosDef)
    (hn : ∀ x, 0 < Physical.N (trial b (s+2) w x).1.1)
    (read : ReferenceBounds (moves n) (2*spacing n)⁻¹
      (readout (moves n) (spacing n) κ (fun _ => samplePoly b (s+2) n w) 0) L)
    (length : ResidualBound κ e μ t P (GravityEquation.fields (freeze (poly b (s+2) w))))
    (tail : ∀ i, observedTail b n m (spatialRhs κ e μ (poly b (s+2) w)) i ≤ Q*(m:ℝ)⁻¹)
    (speed : ∀ i, ‖J (moves n) (spacing n) i (sliceSampler n
      (GravityEquation.canonical ∘ spatialRhs κ e μ (poly b (s+2) w)))‖ ≤ V) :
    SpatialTest (moves n) (spacing n) κ e μ (L+V+Q) (2*P+Q)
      (samplePoly b (s+2) n) (flow b κ e μ (s+2)) w := by
  let g := GravityEquation.fields (freeze (poly b (s+2) w))
  let v := sliceSampler n (GravityEquation.canonical ∘ spatialRhs κ e μ (poly b (s+2) w))
  obtain ⟨hg,pg,eq,vel⟩ := poly_samples b κ e μ (s+2) n hκ hw hp hn
  obtain ⟨a,can,bd⟩ := direct_residual κ e μ t P he hP g hg pg length n 0 hh ⟨le_rfl,ht⟩
  have err (i : Grid n) : ‖J (moves n) (spacing n) i
      (samplePoly b (s+2) n (flow b κ e μ (s+2) w) - v)‖ ≤ Q*(spacing n)^2 := by
    rw [flow_project b κ e μ (s+2) hw hp hn,sample_project]
    exact (tail i).trans (mul_le_mul_of_nonneg_left cut hQ)
  refine ⟨a,by rw [eq]; exact can,?_,?_,?_⟩
  · have le : L ≤ L+V+Q := by linarith
    exact ⟨fun j i l => (read.dw j i l).trans le,
      fun j i m l => (read.dy j i m l).trans le,
      fun j i m l => (read.dz j i m l).trans le,
      fun j i l => (read.rz j i l).trans le⟩
  · intro i
    have e₀ := err i
    rw [map_sub] at e₀
    have pos : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    have h2 : (spacing n)^2 ≤ 1 := by nlinarith only [hh,pos]
    have small := e₀.trans (mul_le_of_le_one_right hQ h2)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add small (speed i)).trans (by linarith))
  · intro i
    have e₀ := err i
    have r := bd i
    unfold g at r
    rw [← vel] at r
    rw [map_sub] at e₀ r ⊢
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add e₀ r).trans_eq (by ring))

#print axioms direct_test
end EMKG.Full.PositiveStep
