import RegNodeSlope

/-! Transfer of the spatial derivative rates to the sampled continuum
trajectory. The bound is valid for each lattice direction and node. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative
open Repair.ProductWords (axis)
open scoped Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def SampleSlope (n : ℕ) (R P k : ℝ) (x z : Phase (Grid n)) : Prop :=
  ∀ i, Real.sqrt ((∑ j, ‖jetSlope n x i j - jetSlope n z i j‖^2) /
      (Fintype.card (Grid n) : ℝ)) ≤ R*(spacing n)^2 + P*(spacing n^2+k^2) ∧
    ∀ j, ‖jetSlope n x i j - jetSlope n z i j‖ ≤
      Real.sqrt (R^2*(2*π)^3) * Real.sqrt (spacing n) + P*(spacing n^2+k^2)

def slopePhase (n : ℕ) (i : Axis) (x : Phase (Grid n)) : Phase (Grid n) :=
  (spacing n)⁻¹ • (translate (axis (n+1) i) x - x)

theorem slope_rms (n : ℕ) (i : Axis) (x v : Phase (Grid n)) :
    Real.sqrt ((∑ j, ‖jetSlope n x i j - jetSlope n v i j‖^2) / (Fintype.card (Grid n) : ℝ)) =
    observedRms (moves n) (spacing n) (slopePhase n i x - slopePhase n i v) := by
  have eq (w : Phase (Grid n)) (j : Grid n) :
      J (moves n) (spacing n) j (slopePhase n i w) = jetSlope n w i j := by
    rw [slopePhase,map_smul,map_sub,translate_J,add_comm (axis (n+1) i) j]
    rfl
  simp only [observedRms,defectSq,mass,map_sub,eq]

theorem sample_slope {n : ℕ} {R P k : ℝ} {x v z : Phase (Grid n)}
    (h : SlopeControl n R x v)
    (near : ∀ i j, ‖jetSlope n v i j - jetSlope n z i j‖ ≤ P*(spacing n ^ 2 + k^2)) :
    SampleSlope n R P k x z := by
  intro i
  have hd := (h i).1
  rw [slope_rms] at hd
  have hr : observedRms (moves n) (spacing n) (slopePhase n i v - slopePhase n i z)
      ≤ P*(spacing n ^ 2 + k^2) := by
    rw [← slope_rms,Real.sqrt_le_iff,div_le_iff₀ (by positivity : 0 < (Fintype.card (Grid n) : ℝ))]
    refine ⟨(norm_nonneg _).trans (near i 0),?_⟩
    refine (Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (near i j) 2).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  constructor
  · rw [slope_rms,← sub_add_sub_cancel _ (slopePhase n i v)]
    exact observed_add hd hr
  · intro j
    exact (norm_sub_le_norm_sub_add_norm_sub _ (jetSlope n v i j) _).trans
      (add_le_add ((h i).2 j) (near i j))

#print axioms sample_slope
end EMKG.Full.Selector
