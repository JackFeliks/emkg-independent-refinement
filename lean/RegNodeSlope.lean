import RegNodes
import RegSlope

/-! The jet slopes of the Fourier comparison approximate the slopes of
the original sampled continuum solution. The loss of one power of h
acts on the spectral tail alone, never on a temporal truncation error. -/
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

theorem node_slope (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    (R H : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (m n : ℕ) (k : ℝ) (u y : SpaceN α m) (z : Phase (Grid n)),
      ‖u-y‖ ≤ R*k^2 →
      (∀ j, ‖J (moves n) (spacing n) j (samplePoly b (s+2) n y - z)‖ ≤ H*(m:ℝ)⁻¹) →
      (m:ℝ)⁻¹ ≤ spacing n ^ 3 →
      ∀ i x, ‖jetSlope n (samplePoly b (s+2) n u) i x - jetSlope n z i x‖ ≤
        W*(spacing n ^ 2+k^2) := by
  obtain ⟨D,hD,fac⟩ := node_band_factor b s ord
  refine ⟨D*R+2*H,by positivity,?_⟩
  intro m n k u y z close tail third i x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  let S := samplePoly b (s+2) n (m := m)
  let A := J (moves n) (spacing n) (moves n i x)
  let B := J (moves n) (spacing n) x
  have eq : jetSlope n (S u) i x - jetSlope n z i x = (spacing n)⁻¹ •
      ((A (S (u-y)) - B (S (u-y))) + (A (S y - z) - B (S y - z))) := by
    unfold jetSlope A B
    simp only [map_sub]
    rw [← smul_sub]
    congr 1
    abel
  have r : ‖A (S (u-y)) - B (S (u-y))‖ ≤ D*(R*k^2)*spacing n :=
    (fac m n (u-y) i x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left close hD) hh.le)
  have tail' j := (tail j).trans (mul_le_mul_of_nonneg_left third hH)
  have e : ‖A (S y - z) - B (S y - z)‖ ≤ H*spacing n^3+H*spacing n^3 :=
    (norm_sub_le _ _).trans (add_le_add (tail' _) (tail' _))
  rw [eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_le_iff₀ hh]
  refine (norm_add_le _ _).trans ((add_le_add r e).trans ?_)
  linarith only [mul_nonneg (mul_nonneg hD hR) (pow_nonneg hh.le 3),
    mul_nonneg (mul_nonneg hH hh.le) (sq_nonneg k)]

#print axioms node_slope
end EMKG.Full.Selector
