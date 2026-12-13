import EMKGLimit
import PoissonBound

/-! Quantitative projection with one constant translation of the two
scalar fields, followed by a mean-zero Poisson solve. The estimate uses
the Gauss residual before projection and the fourth-order charge mean.
It does not divide by the amplitude of either scalar field. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.Projection
open scoped Real
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

def correctionCost (e C M B : ℝ) :=
  (3 * (2 * π))^2 * (B + |e| * (Real.sqrt C * (M+M) + C))^2

private theorem source_change (e C M B d σ t h : ℝ) (p φ : Repair.Projection.Plane)
    (hC : 0 ≤ C) (_hM : 0 ≤ M) (hh : 0 < h) (hh' : h ≤ 1) (hs : σ^2 = 1)
    (ht : |t| ≤ Real.sqrt C * h^2) (hp : |p.2| ≤ M) (hφ : |φ.1| ≤ M)
    (hd : |d + e * charge p φ| ≤ B * h^2) :
    |d + e * charge (changeP p (1,0) t) (changePhi φ (1,0) σ t)| ≤
      (B + |e| * (Real.sqrt C * (M+M) + C)) * h^2 := by
  have ha : |σ| = 1 := by
    have H := sq_abs σ
    nlinarith [abs_nonneg σ]
  have hl : |Repair.Projection.slope p φ (1,0) σ| ≤ M+M := by
    simp only [Repair.Projection.slope,Repair.Projection.charge,one_mul,mul_zero,zero_mul,neg_zero,zero_add,add_zero,mul_one]
    exact (abs_add_le _ _).trans (add_le_add hφ (by rw [abs_mul,ha,one_mul]; exact hp))
  have ht2 : t^2 ≤ C*h^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hC] at H
    exact H.trans (mul_le_mul_of_nonneg_left
      (by have hs' : h^2 ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg h)]) hC)
  have heq : d + e * charge (changeP p (1,0) t) (changePhi φ (1,0) σ t) =
      (d + e * charge p φ) + e * (t * Repair.Projection.slope p φ (1,0) σ + σ * t^2) := by
    rw [point_charge p φ _ (by norm_num [sqNorm])]
    ring
  rw [heq]
  apply (abs_add_le _ _).trans
  rw [add_mul,abs_mul e]
  have hb : |t * Repair.Projection.slope p φ (1,0) σ + σ * t^2| ≤
      (Real.sqrt C * (M+M) + C) * h^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,ha,one_mul,abs_of_nonneg (sq_nonneg t)]
    have H := mul_le_mul ht hl (abs_nonneg _) (by positivity)
    rw [add_mul, mul_right_comm (Real.sqrt C)]
    exact add_le_add H ht2
  exact add_le_add hd (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))

/-- The empty difference word in the mesh-uniform Poisson estimate
controls the unweighted sum of squared electric corrections. -/
theorem correct_one_grid {n : ℕ} (e C M B : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (y : Phase (Grid n)) (hh : spacing n ≤ 1)
    (quad : |meanCharge y.2.2.2 y.2.1.2| ≤ C * spacing n ^ 4)
    (bound : ∀ x, |(y.2.2.2 x).2| ≤ M ∧ |(y.2.1.2 x).1| ≤ M)
    (raw : ∀ x, |divE (axis (n+1)) (spacing n) y.2.2.1 x +
      e * charge (y.2.2.2 x) (y.2.1.2 x)| ≤ B * spacing n ^ 2) :
    ∃ (σ t : ℝ) (W : Axis → Grid n → ℝ), σ^2 = 1 ∧ t^2 ≤ C * spacing n ^ 4 ∧
      (∃ u : Grid n → ℝ, (∑ x, u x) = 0 ∧
        W = Repair.Projection.gradient (axis (n+1)) (spacing n) u) ∧
      (∀ x, divE (axis (n+1)) (spacing n) (y.2.2.1 + W) x +
        e * charge (changeP (y.2.2.2 x) (1,0) t) (changePhi (y.2.1.2 x) (1,0) σ t) = 0) ∧
      (∑ i, Repair.PoissonBound.power (W i)) ≤
        (Fintype.card (Grid n) : ℝ) * correctionCost e C M B * spacing n ^ 4 := by
  have h : 0 < spacing n := Repair.ProductWords.step_pos _
  have per : ((n+1 : ℕ) : ℝ) * spacing n = 2*π := (mul_comm _ _).trans (spacing_period n)
  obtain ⟨σ,t,u,hs,ht,_,hu,exactG,est⟩ :=
    Repair.PoissonBound.controlled_transfer (spacing n) e C h.ne' per hC
      y.2.2.2 y.2.1.2 y.2.2.1 (1,0) (by norm_num [sqNorm]) quad
  refine ⟨σ,t,Repair.Projection.gradient (axis (n+1)) (spacing n) u,hs,?_,⟨u,hu,rfl⟩,exactG,?_⟩
  · have H := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hC] at H
    exact H.trans_eq (by ring)
  have H := est ({[]} : Finset (List Axis))
  simp only [Finset.sum_singleton, Repair.PoissonBound.jet, Fintype.card_fin, Nat.cast_ofNat] at H
  apply H.trans
  let R := B + |e| * (Real.sqrt C * (M+M) + C)
  let g := fun x => divE (axis (n+1)) (spacing n) y.2.2.1 x +
    e * charge (changeP (y.2.2.2 x) (1,0) t) (changePhi (y.2.1.2 x) (1,0) σ t)
  have hx (x : Grid n) : |g x| ≤ R * spacing n ^ 2 :=
    source_change e C M B _ σ t _ _ _ hC hM h hh hs ht (bound x).1 (bound x).2 (raw x)
  have total : Repair.PoissonBound.power g ≤
      (Fintype.card (Grid n) : ℝ) * (R * spacing n ^ 2)^2 := by
    unfold Repair.PoissonBound.power
    calc
      _ ≤ ∑ _x : Grid n, (R * spacing n ^ 2)^2 := Finset.sum_le_sum fun x _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx x) 2
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left total (sq_nonneg _)).trans
  unfold correctionCost R
  ring_nf
  exact le_rfl

#print axioms correct_one_grid
end EMKG.Full
