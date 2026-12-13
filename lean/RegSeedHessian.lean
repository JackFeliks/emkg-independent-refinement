import PoissonBound

/-! Discrete elliptic regularity on a periodic grid. The full squared
Hessian of a scalar potential has exactly the mass of its Laplacian.
Thus the unscaled first differences of the electric correction gain one
mesh factor from a bound on the scalar source alone. -/

noncomputable section
namespace Repair.PoissonBound
open Repair.Projection Finset
set_option maxHeartbeats 1500000
variable {D : Type*} [Fintype D] [DecidableEq D] {L : ℕ} [NeZero L]

theorem edge_pair_lap (u v : Grid D L → ℝ) :
    (∑ i, ∑ x, (u (x + axis L i) - u x) * (v (x + axis L i) - v x)) =
      -(∑ x, v x * lap (axis L) u x) := by
  simp only [lap, mul_sum]
  rw [sum_comm (f := fun x i => v x * ((u (x + axis L i) - u x) - (u x - u (x - axis L i)))),
    ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have H := Equiv.sum_comp (Equiv.addRight (axis L i))
    (fun x => v x * (u x - u (x - axis L i)))
  simp only [Equiv.coe_addRight, add_sub_cancel_right] at H
  simp only [mul_sub (v _) (u _ - u _) (u _ - u _), sum_sub_distrib]
  rw [← H, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  ring

theorem hessian_identity (u : Grid D L → ℝ) :
    (∑ i : D, edges (fun x => u (x + axis L i) - u x)) =
      power (lap (axis L) u) := by
  have H (i : D) : edges (fun x => u (x + axis L i) - u x) =
      -(∑ x, (u (x + axis L i) - u x) *
        (lap (axis L) u (x + axis L i) - lap (axis L) u x)) := by
    have B := lap_energy (axis L) (Projection.gradient (axis L) 1 u i)
    simp only [lap_step, Projection.gradient, div_one] at B
    exact (neg_eq_iff_eq_neg.mp B.symm)
  simp_rw [H]
  rw [sum_neg_distrib, edge_pair_lap, neg_neg]
  simp only [power, sq]

theorem correction_edge_mass (u : Grid D L → ℝ) (h : ℝ) (i : D) :
    (∑ j, power (fun x => Projection.gradient (axis L) h u j (axis L i + x) -
      Projection.gradient (axis L) h u j x)) ≤ power (lap (axis L) u) / h^2 := by
  have E : (∑ j, power (fun x => Projection.gradient (axis L) h u j (axis L i + x) -
      Projection.gradient (axis L) h u j x)) =
      edges (fun x => u (x + axis L i) - u x) / h^2 := by
    simp only [edges, power, sum_div]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    rw [add_comm (axis L i) x]
    simp only [Projection.gradient]
    rw [add_right_comm x (axis L i) (axis L j)]
    ring
  rw [E, ← hessian_identity]
  exact div_le_div_of_nonneg_right
    (single_le_sum (f := fun k => edges (fun x => u (x + axis L k) - u x))
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
    (sq_nonneg _)

#print axioms hessian_identity
#print axioms correction_edge_mass
end Repair.PoissonBound
