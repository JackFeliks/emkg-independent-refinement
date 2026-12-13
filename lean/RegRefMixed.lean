import WaveRate

/-! A second translation of the same sampled polynomial costs a second
factor of the spacing. The arbitrary offset includes the periodic seam. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Relative PositiveStep TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]
open Family

theorem mixed_band_edges (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    {D : Sets α} (d : Family.Domain D b (s+2) lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (w : SpaceN α m), w ∈ D m →
      ∀ i l x, ‖J (moves n) (spacing n) (moves n i x) (translate (Repair.ProductWords.axis (n+1) l) (samplePoly b (s+2) n w) - samplePoly b (s+2) n w) -
        J (moves n) (spacing n) x (translate (Repair.ProductWords.axis (n+1) l) (samplePoly b (s+2) n w) - samplePoly b (s+2) n w)‖ ≤ C*(spacing n)^2 := by
  have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
  have pos := d.pos
  refine ⟨2*(samplingScale*((2*‖realSample b‖)*d.B)),by positivity,?_⟩
  intro m n w hw i l x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  obtain ⟨v,hv,eq⟩ := shift_size b (s+1) w l (spacing n) hh
  obtain ⟨u,hu,eq'⟩ := shift_size b s v i (spacing n) hh
  rw [← shift_phase b (s+1) n v w l eq]
  have ob := sampler_estimate (show 4 ≤ s by omega) (by positivity)
    (poly_fourier_size b s u) n x
  have size := hv.trans (mul_le_mul_of_nonneg_left (d.bounded m w hw) hh.le)
  have size' := hu.trans (mul_le_mul_of_nonneg_left size hh.le)
  let a := Repair.ProductWords.axis (n+1) i
  rw [show moves n i x = a+x from add_comm x a, ← translate_J, ← map_sub,
    ← shift_phase b s n u v i eq']
  refine ob.trans ?_
  rw [show 2*(samplingScale*((2*‖realSample b‖)*d.B))*(spacing n)^2 =
    2*(samplingScale*((2*‖realSample b‖)*(spacing n*(spacing n*d.B)))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left size' (by positivity)) (by positivity)) (by positivity)

#print axioms mixed_band_edges
end EMKG.Full.Selector
