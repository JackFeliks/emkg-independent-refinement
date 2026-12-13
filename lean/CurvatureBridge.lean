import GammaDerivative
import Coordinates
import GammaSquare

/-!
Comparison of the rank-one curvature density in physical coordinates
with the curvature quadratic form in a moving frame.
-/
noncomputable section
namespace EMKG.Physical
open Matrix
set_option maxHeartbeats 1000000

private theorem combine (n v m κ a b d c w : ℝ) (hn : 0 < n) :
    2 * ((m * v * (c - d * a) + n * v * (d * (b - a^2) / 2 - w + a * c) -
      n * v * ((d * (b - a^2) - 2 * w + 2 * a * c) / 4)) / κ) =
    n * v / κ * (d * (b - a^2) / 2 - w + a * c + 2 * (m/n) * (c - d*a)) := by
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  congr 1
  field_simp
  ring

private theorem split_curvature (κ : ℝ) (X : V) (Y : I → V) :
    curvature κ X Y =
      ((∑ i, ∑ j, ∑ k, (gamma X Y k i j * K X Y k i j - gamma X Y k i k * K X Y j i j)) -
       N X * vol X * ∑ i, ∑ j, inv X i j * ∑ k, ∑ m,
         (gamma X Y k k m * gamma X Y m i j - gamma X Y k j m * gamma X Y m i k)) / κ := by
  unfold curvature
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- The diagonal spatial symbol of the physical Christoffel density in
an arbitrary covector direction. The factor two extracts its Hessian. -/
theorem curvature_rank (κ : ℝ) (X : V) (F : Repair.Frame.Chart) (hf : Fits F X)
    (l : I → ℝ) (u : V) :
    2 * curvature κ X (fun i => l i • u) =
      Repair.Frame.curvatureForm F (vol X) κ l (jet u) (jet u) := by
  rw [split_curvature, gamma_derivative_rank, gamma_square X l u, Repair.Frame.curvature_diagonal]
  simp only [Repair.Frame.raisedSq, Repair.Frame.raisedTrace, Repair.Frame.lowered,
    hf.inverse, hf.lapse, tensor_jet, lapse_jet]
  exact combine _ _ _ _ _ _ _ _ _ hf.pos

#print axioms curvature_rank
end EMKG.Physical
