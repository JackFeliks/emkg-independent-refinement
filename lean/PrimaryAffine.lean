import PhysicalJoint

/-! Convexity of the compact chart keeps each affine cell in it. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Physical
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
variable {κ e μ T t ε k : ℝ} {f : Fields} {n N : ℕ} {y : Phase (Grid n)}

open Relative

theorem inside_affine {U : Region} {x y : Phase (Grid n)} {θ : ℝ}
    (a : Inside (moves n) (spacing n) U x) (b : Inside (moves n) (spacing n) U y)
    (ht : θ ∈ Icc (0:ℝ) 1) : Inside (moves n) (spacing n) U (affine θ x y) := by
  have E : affine θ x y = x + θ • (y - x) := by unfold affine; module
  rw [E]
  intro j
  have W := U.hv.add_smul_sub_mem (a j) (b j) ht
  simp only [slots,map_add,map_smul,map_sub,add_sub_add_left_eq_sub,add_assoc] at W ⊢
  exact W

#print axioms inside_affine
end EMKG.Full.Geometry.Charged.Jets.Cauchy
