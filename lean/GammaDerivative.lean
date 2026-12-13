import PhysicalRegular

/-!
The contraction of the rank-one Christoffel symbol with the derivative
of the densitized inverse metric. All contractions are in the physical
coordinates. In particular the lapse perturbation is allowed to vary.
-/
noncomputable section
namespace EMKG.Physical
open Matrix Finset
set_option maxHeartbeats 900000

namespace CurvatureAlgebra

private theorem sym_entry {A : Mat} (h : Aᵀ = A) (i j : I) : A j i = A i j :=
  congrArg (fun M : Mat => M i j) h

private theorem coeff_trace (A S : Mat) (hs : Sᵀ = S) :
    (∑ i, ∑ j, A i j * S i j) = (A * S).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sym_entry hs i j]

private theorem triple (A S : Mat) (i j : I) :
    (∑ a, ∑ b, A i a * S a b * A b j) = (A * S * A) i j := by
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]

private def weight (A S : Mat) (a b : ℝ) :=
  (a + b * (A * S).trace / 2) • A - b • (A * S * A)

private theorem weight_symm (A S : Mat) (a b : ℝ) (ha : Aᵀ = A) (hs : Sᵀ = S) :
    (weight A S a b)ᵀ = weight A S a b := by
  simp only [weight, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
    ha, hs, Matrix.mul_assoc]

private theorem K_entry (X : V) (l : I → ℝ) (u : V) (k i j : I) :
    K X (fun a => l a • u) k i j =
      l k * weight (q X)⁻¹ (q u) (N u * vol X) (N X * vol X) i j := by
  have he : K X (fun a => l a • u) k i j = l k * K X (fun _ => u) k i j :=
    K_scale (l k) X (fun _ => u) k i j
  rw [he]
  simp only [K, inv, coeff_trace _ _ (q_symmetric u), triple, weight,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem G_entry (X : V) (l : I → ℝ) (u : V) (k i j : I) :
    gamma X (fun a => l a • u) k i j =
      (l i * ((q X)⁻¹ * q u) k j + l j * ((q X)⁻¹ * q u) k i -
        ((q X)⁻¹ *ᵥ l) k * q u i j) / 2 := by
  unfold gamma
  congr 1
  simp only [inv, q_scale, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sym_entry (q_symmetric u) a j, sym_entry (q_symmetric u) a i]
  ring

private theorem G_contract (M S : Mat) (l r : I → ℝ) (G : I → I → I → ℝ)
    (hg : ∀ k i j, G k i j = (l i * M k j + l j * M k i - r k * S i j) / 2)
    (hz : Mᵀ *ᵥ l = S *ᵥ r) (i j : I) :
    (∑ k, G k i j * l k) =
      (l i * (S *ᵥ r) j + l j * (S *ᵥ r) i - (l ⬝ᵥ r) * S i j) / 2 := by
  rw [← hz]
  simp only [hg, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

private theorem G_trace (M S : Mat) (l r : I → ℝ) (G : I → I → I → ℝ)
    (hg : ∀ k i j, G k i j = (l i * M k j + l j * M k i - r k * S i j) / 2)
    (hz : Mᵀ *ᵥ l = S *ᵥ r) (i : I) :
    (∑ k, G k i k) = l i * M.trace / 2 := by
  calc
    _ = (l i * M.trace + (Mᵀ *ᵥ l) i - (S *ᵥ r) i) / 2 := by
      simp only [hg, Matrix.trace, Matrix.diag_apply, Matrix.mulVec, Matrix.transpose_apply,
        dotProduct, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    _ = _ := by rw [hz]; ring

private theorem pair (B : Mat) (l z : I → ℝ) :
    l ⬝ᵥ (B *ᵥ z) = ∑ i, ∑ j, l i * B i j * z j := by
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]

private theorem contract_weight (S B : Mat) (l z : I → ℝ) (a d : ℝ)
    (hs : Sᵀ = S) (hb : Bᵀ = B) :
    (∑ i, ∑ j, ((l i * z j + l j * z i - d * S i j) / 2 * B i j -
      l i * a / 2 * l j * B i j)) =
      l ⬝ᵥ (B *ᵥ z) - d * (B * S).trace / 2 - a * (l ⬝ᵥ (B *ᵥ l)) / 2 := by
  have hc : z ⬝ᵥ (B *ᵥ l) = l ⬝ᵥ (B *ᵥ z) := by
    simpa only [hb] using Matrix.dotProduct_transpose_mulVec B z l
  have he : l ⬝ᵥ (B *ᵥ z) = (l ⬝ᵥ (B *ᵥ z) + z ⬝ᵥ (B *ᵥ l)) / 2 := by rw [hc]; ring
  rw [he, ← coeff_trace _ _ hs]
  simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

private theorem contract (A S : Mat) (l : I → ℝ) (G : I → I → I → ℝ)
    (hg : ∀ k i j, G k i j = (l i * (A * S) k j + l j * (A * S) k i -
      (A *ᵥ l) k * S i j) / 2)
    (ha : Aᵀ = A) (hs : Sᵀ = S) (B : Mat) (hb : Bᵀ = B) :
    (∑ i, ∑ j, ∑ k, (G k i j * (l k * B i j) - G k i k * (l j * B i j))) =
      l ⬝ᵥ (B *ᵥ (S *ᵥ (A *ᵥ l))) - (l ⬝ᵥ (A *ᵥ l)) * (B * S).trace / 2 -
      (A * S).trace * (l ⬝ᵥ (B *ᵥ l)) / 2 := by
  have hz : (A * S)ᵀ *ᵥ l = S *ᵥ (A *ᵥ l) := by
    rw [Matrix.transpose_mul, hs, ha, Matrix.mulVec_mulVec]
  rw [← contract_weight S B _ _ _ _ hs hb]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sub_distrib]
  simp only [← mul_assoc, ← Finset.sum_mul, G_contract _ _ _ _ _ hg hz, G_trace _ _ _ _ _ hg hz]

private theorem weight_form (A S : Mat) (l : I → ℝ) (a b : ℝ)
    (ha : Aᵀ = A) (hs : Sᵀ = S) :
    let B := weight A S a b
    let r := A *ᵥ l
    let z := S *ᵥ r
    let M := A * S
    l ⬝ᵥ (B *ᵥ z) - (l ⬝ᵥ r) * (B * S).trace / 2 -
      M.trace * (l ⬝ᵥ (B *ᵥ l)) / 2 =
    a * (l ⬝ᵥ (A *ᵥ z) - (l ⬝ᵥ r) * M.trace) +
    b * ((l ⬝ᵥ r) * ((M * M).trace - M.trace ^ 2) / 2 -
      z ⬝ᵥ (A *ᵥ z) + M.trace * (l ⬝ᵥ (A *ᵥ z))) := by
  have hw (z : I → ℝ) : l ⬝ᵥ ((A * S * A) *ᵥ z) = (S *ᵥ (A *ᵥ l)) ⬝ᵥ (A *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, hs, ha, ← Matrix.mulVec_mulVec]
  have hc : l ⬝ᵥ ((A * S * A) *ᵥ l) = l ⬝ᵥ (A *ᵥ (S *ᵥ (A *ᵥ l))) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  dsimp only
  simp only [weight, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.mul_assoc (A * S) A S, hc, hw]
  ring

end CurvatureAlgebra

open CurvatureAlgebra

/-- The term with one Christoffel symbol and one differentiated metric density. -/
theorem gamma_derivative_rank (X : V) (l : I → ℝ) (u : V) :
    (∑ i, ∑ j, ∑ k, (gamma X (fun a => l a • u) k i j * K X (fun a => l a • u) k i j -
      gamma X (fun a => l a • u) k i k * K X (fun a => l a • u) j i j)) =
    let A := (q X)⁻¹
    let S := q u
    let r := A *ᵥ l
    let z := S *ᵥ r
    let M := A * S
    (N u * vol X) * (l ⬝ᵥ (A *ᵥ z) - (l ⬝ᵥ r) * M.trace) +
    (N X * vol X) * ((l ⬝ᵥ r) * ((M * M).trace - M.trace ^ 2) / 2 -
      z ⬝ᵥ (A *ᵥ z) + M.trace * (l ⬝ᵥ (A *ᵥ z))) := by
  have ha : ((q X)⁻¹)ᵀ = (q X)⁻¹ := by rw [Matrix.transpose_nonsing_inv, q_symmetric]
  have hs := q_symmetric u
  simp only [K_entry]
  rw [contract _ _ _ _ (G_entry X l u) ha hs _ (weight_symm _ _ _ _ ha hs)]
  exact weight_form _ _ _ _ _ ha hs

#print axioms gamma_derivative_rank
end EMKG.Physical
