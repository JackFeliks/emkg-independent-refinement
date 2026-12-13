import GaussCell

/-! The mean absolute Gauss defect during interpolation is fourth order
in the spatial spacing and second order in the time step. There is no
relation between the two refinement indices. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open PositiveStep
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

private theorem interpolation_order (e h k T C L : ℝ) (hk : 0 ≤ k) (cut : k ≤ T)
    (hC : 0 ≤ C) (hL : 0 ≤ L) :
    |e|/2 * (2*(C*(h^2+k^2)) + L*k)^2 ≤ |e| * (2*C + 2*C*T + L)^2 * (h^4 + k^2) := by
  let D := 2*C + 2*C*T + L
  have ht := hk.trans cut
  have p : 2*C ≤ D := by
    unfold D
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*C*T)).trans
      (le_add_of_nonneg_right hL)
  have q : 2*C*T + L ≤ D := add_le_add_left (le_add_of_nonneg_left (by positivity)) L
  have r : 2*(C*(h^2+k^2)) + L*k ≤ D*(h^2+k) := by
    calc
      _ = 2*C*h^2 + (2*C*k + L)*k := by ring
      _ ≤ D*h^2 + D*k := by
        apply add_le_add (mul_le_mul_of_nonneg_right p (sq_nonneg _))
        apply mul_le_mul_of_nonneg_right _ hk
        exact (add_le_add_left (mul_le_mul_of_nonneg_left cut (by positivity)) L).trans q
      _ = _ := (mul_add _ _ _).symm
  have m : (h^2+k)^2 ≤ 2*(h^4+k^2) := by nlinarith only [sq_nonneg (h^2-k)]
  calc
    _ ≤ |e|/2 * (D*(h^2+k))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) r 2) (by positivity)
    _ = |e|/2 * D^2 * (h^2+k)^2 := by rw [mul_pow,mul_assoc]
    _ ≤ |e|/2 * D^2 * (2*(h^4+k^2)) := mul_le_mul_of_nonneg_left m (by positivity)
    _ = _ := by unfold D; ring

theorem gaussError_order (e : ℝ) {T C L : ℝ} (ht : 0 ≤ T) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (n N : ℕ) (hN : 0 < N) :
    gaussError e T C L (n,N) ≤ |e| * (2*C + 2*C*T + L)^2 *
      ((spacing n)^4 + (T/(N:ℝ))^2) := by
  have one : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact interpolation_order e (spacing n) (T/(N:ℝ)) T C L (by positivity)
    (div_le_self ht one) hC hL

#print axioms gaussError_order
end EMKG.Full.Geometry.Charged.Jets.Cauchy
