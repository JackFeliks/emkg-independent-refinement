import WaveRate

/-! Uniform edges for every endpoint of the Fourier comparison. The
coefficient norm controls one translation at a cost of one Sobolev
weight, uniformly in the independent auxiliary cutoff. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Relative PositiveStep TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α]
open Family

theorem node_band_factor (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (m n : ℕ) (w : SpaceN α m),
      ∀ i x, ‖J (moves n) (spacing n) (moves n i x) (samplePoly b (s+2) n w) -
        J (moves n) (spacing n) x (samplePoly b (s+2) n w)‖ ≤ D*‖w‖*spacing n := by
  have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
  refine ⟨2*(samplingScale*(2*‖realSample b‖)),by positivity,?_⟩
  intro m n w i x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  obtain ⟨v,hv,eq⟩ := shift_size b (s+1) w i (spacing n) hh
  have ob := sampler_estimate (show 4 ≤ s+1 by omega) (by positivity)
    (poly_fourier_size b (s+1) v) n x
  let a := Repair.ProductWords.axis (n+1) i
  rw [show moves n i x = a+x from add_comm x a, ← translate_J, ← map_sub,
    ← shift_phase b (s+1) n v w i eq]
  refine ob.trans ?_
  rw [show 2*(samplingScale*(2*‖realSample b‖))*‖w‖*spacing n =
    2*(samplingScale*((2*‖realSample b‖)*(spacing n*‖w‖))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)) (by positivity)

theorem node_band_edges (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (t R δ : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (k : ℝ) (N : ℕ) (u : ℕ → SpaceN α m),
      0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      (∀ j ≤ N, ‖u j - exactNodes b s m f k j‖ ≤ R*k^2) →
      ∀ j ≤ N, ∀ i x, ‖J (moves n) (spacing n) (moves n i x) (samplePoly b (s+2) n (u j)) -
        J (moves n) (spacing n) x (samplePoly b (s+2) n (u j))‖ ≤ C*spacing n := by
  obtain ⟨A,hA,h⟩ := slab_state_cap b (s+2) t (GravityEquation.state f)
    (GravityEquation.state_regular f hf) (GravityEquation.state_periodic f hf pf)
  obtain ⟨D,hD,fac⟩ := node_band_factor b s ord
  refine ⟨D*(R*δ^2+A),by positivity,?_⟩
  intro m n k N u hk sk time close j hj i x
  have exactB : ‖exactNodes b s m f k j‖ ≤ A :=
    tapered_project_bound b (s+2) m _ (h (j*k) ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hk.le).trans time⟩)
  have bd : ‖u j‖ ≤ R*δ^2+A :=
    (norm_le_norm_sub_add (u j) (exactNodes b s m f k j)).trans
      (add_le_add ((close j hj).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le sk 2) hR)) exactB)
  exact (fac m n (u j) i x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bd hD) (Repair.ProductWords.step_pos _).le)

#print axioms node_band_factor
#print axioms node_band_edges
end EMKG.Full.Selector
