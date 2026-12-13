import Coordinates

/-! Quadratic Christoffel contraction for an arbitrary real covector.
The twice-connection matrices split into a symmetric part and a rank-two
alternating part after raising the first index. No division by a metric
entry or a covector component is used. -/
noncomputable section
namespace EMKG.Physical
open Matrix Finset
set_option maxHeartbeats 1500000
namespace Connection
abbrev Vec := I → ℝ

private theorem swap (A : Mat) (ha : Aᵀ = A) (a b : Vec) :
    a ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (A *ᵥ a) := by
  simpa only [ha] using dotProduct_transpose_mulVec A a b

def wedge (A : Mat) (l a : Vec) : Mat :=
  vecMulVec (A *ᵥ a) l - vecMulVec (A *ᵥ l) a

def conn (A S : Mat) (l : Vec) (i : I) := l i • (A*S) + wedge A l (S i)

private theorem wedge_trace (A : Mat) (ha : Aᵀ = A) (l a : Vec) :
    (wedge A l a).trace = 0 := by
  rw [wedge, trace_sub, trace_vecMulVec, trace_vecMulVec, dotProduct_comm _ l,
    dotProduct_comm _ a, swap A ha l a, sub_self]

private theorem orthogonal (A S : Mat) (ha : Aᵀ = A) (hs : Sᵀ = S) (l a : Vec) :
    (A*S*wedge A l a).trace = 0 := by
  have ht : (A*S*A)ᵀ = A*S*A := by simp only [transpose_mul, ha, hs, Matrix.mul_assoc]
  rw [wedge, Matrix.mul_sub, mul_vecMulVec, mul_vecMulVec, trace_sub,
    trace_vecMulVec, trace_vecMulVec, mulVec_mulVec, mulVec_mulVec,
    dotProduct_comm _ l, dotProduct_comm _ a, swap _ ht l a, sub_self]

private theorem wedge_prod (A : Mat) (ha : Aᵀ = A) (l a b : Vec) :
    (wedge A l a * wedge A l b).trace =
      2 * (a ⬝ᵥ (A *ᵥ l)) * (b ⬝ᵥ (A *ᵥ l)) - 2 * (l ⬝ᵥ (A *ᵥ l)) * (a ⬝ᵥ (A *ᵥ b)) := by
  simp only [wedge, Matrix.sub_mul, Matrix.mul_sub, trace_sub, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct_comm (A *ᵥ a), dotProduct_comm (A *ᵥ l),
    swap A ha l a, swap A ha l b, swap A ha b a]
  ring

theorem conn_prod (A S : Mat) (ha : Aᵀ = A) (hs : Sᵀ = S) (l : Vec) (i j : I) :
    (conn A S l j * conn A S l i).trace =
      l i * l j * (A*S*(A*S)).trace + 2 * (S *ᵥ (A *ᵥ l)) i * (S *ᵥ (A *ᵥ l)) j -
      2 * (l ⬝ᵥ (A *ᵥ l)) * (S i ⬝ᵥ (A *ᵥ S j)) := by
  rw [conn, conn, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    trace_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    trace_smul, trace_smul, trace_smul, trace_smul, trace_mul_comm (wedge A l (S j)) (A*S),
    orthogonal A S ha hs, orthogonal A S ha hs, wedge_prod _ ha, swap A ha (S j) (S i)]
  simp only [smul_eq_mul, mulVec]
  ring

theorem conn_trace (A S : Mat) (ha : Aᵀ = A) (l : Vec) (i : I) :
    (conn A S l i).trace = l i * (A*S).trace := by
  rw [conn, trace_add, trace_smul, wedge_trace _ ha, add_zero, smul_eq_mul]

theorem conn_apply (A S : Mat) (hs : Sᵀ = S) (l : Vec) (k i j : I) :
    conn A S l i k j = l i * (A*S) k j + l j * (A*S) k i - (A *ᵥ l) k * S i j := by
  have he : (A *ᵥ S i) k = (A*S) k i := by
    have H (a : I) : S i a = S a i := congrArg (fun m : Mat => m a i) hs
    simp only [mulVec, dotProduct, Matrix.mul_apply, H]
  simp only [conn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wedge,
    Matrix.sub_apply, vecMulVec_apply, he]
  ring

theorem conn_eq (X : V) (l : Vec) (u : V) (k i j : I) :
    conn (q X)⁻¹ (q u) l i k j = 2 * gamma X (fun a => l a • u) k i j := by
  rw [conn_apply _ _ (q_symmetric u)]
  have he (a b : I) : q u b a = q u a b :=
    congrArg (fun m : Mat => m a b) (q_symmetric u)
  unfold gamma
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [q_scale, inv, Matrix.mul_apply, mulVec, dotProduct, mul_sum, sum_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [he a j, he a i]
  ring

private theorem conn_contract (A S : Mat) (ha : Aᵀ = A) (hs : Sᵀ = S) (l : Vec) (i j : I) :
    (∑ k, l k * conn A S l i k j) =
      l i * (S *ᵥ (A *ᵥ l)) j + l j * (S *ᵥ (A *ᵥ l)) i - (l ⬝ᵥ (A *ᵥ l)) * S i j := by
  have he : S *ᵥ (A *ᵥ l) = (A*S)ᵀ *ᵥ l := by
    rw [transpose_mul, ha, hs, mulVec_mulVec]
  simp only [conn_apply _ _ hs]
  generalize A *ᵥ l = r at he ⊢
  rw [he]
  simp only [Matrix.mulVec, transpose_apply, dotProduct, mul_sum, sum_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

def blockTerm (A S : Mat) (l : Vec) (i j : I) :=
  let z := S *ᵥ (A *ᵥ l)
  let d := l ⬝ᵥ (A *ᵥ l)
  let M := A*S
  M.trace * (l i*z j + l j*z i - d*S i j) -
    (l i*l j * (M*M).trace + 2*z i*z j - 2*d*(S i ⬝ᵥ (A *ᵥ S j)))

theorem gamma_block (X : V) (l : Vec) (u : V) (i j : I) :
    (∑ k, ∑ m, (gamma X (fun a => l a • u) k k m * gamma X (fun a => l a • u) m i j -
      gamma X (fun a => l a • u) k j m * gamma X (fun a => l a • u) m i k)) =
    blockTerm (q X)⁻¹ (q u) l i j / 4 := by
  let A := (q X)⁻¹
  let S := q u
  let G := gamma X (fun a => l a • u)
  have ha : Aᵀ = A := by unfold A; rw [Matrix.transpose_nonsing_inv, q_symmetric]
  have hs : Sᵀ = S := q_symmetric u
  have sym (k m : I) : G k k m = G k m k := by
    have H : S m k = S k m := congrArg (fun M : Mat => M k m) hs
    have he : conn A S l k k m = conn A S l m k k := by
      rw [conn_apply _ _ hs,conn_apply _ _ hs,H,add_comm]
    unfold A S at he
    rw [conn_eq, conn_eq] at he
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he
  have h₁ : (∑ k, ∑ m, G k k m * G m i j) =
      ((A*S).trace * (∑ m, l m * conn A S l i m j)) / 4 := by
    rw [sum_comm]
    have trc (m : I) : (∑ k, 2 * G k k m) = l m * (A*S).trace := by
      rw [← conn_trace A S ha l]
      simp only [Matrix.trace, diag_apply, A, S, conn_eq, sym]
      rfl
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_mul, ← mul_assoc, mul_comm (A*S).trace, ← trc, ← mul_sum]
    change _ = _ * conn (q X)⁻¹ (q u) l i m j / 4
    rw [conn_eq]
    change _ = _ * (2 * G m i j) / 4
    ring
  have h₂ : (∑ k, ∑ m, G k j m * G m i k) =
      (conn A S l j * conn A S l i).trace / 4 := by
    simp only [trace, diag_apply, Matrix.mul_apply, A, S, conn_eq, sum_div, G]
    exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring
  change (∑ k, ∑ m, (G k k m * G m i j - G k j m * G m i k)) = blockTerm A S l i j / 4
  simp only [sum_sub_distrib]
  rw [h₁,h₂,conn_prod _ _ ha hs,conn_contract _ _ ha hs,← sub_div]
  rfl


private theorem trace_sum (A B : Mat) (hb : Bᵀ = B) :
    (A*B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show B j i = B i j from congrArg (fun M : Mat => M i j) hb]

private theorem pair_sum (A : Mat) (l z : Vec) :
    l ⬝ᵥ (A *ᵥ z) = ∑ i, ∑ j, l i * A i j * z j := by
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]

private theorem square_sum (A S : Mat) (ha : Aᵀ = A) (hs : Sᵀ = S) :
    (A*S*(A*S)).trace = ∑ i, ∑ j, A i j * (S i ⬝ᵥ (A *ᵥ S j)) := by
  have he : (S*A*S)ᵀ = S*A*S := by simp only [transpose_mul, hs, ha, Matrix.mul_assoc]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc S A S, trace_sum _ _ he]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dotProduct_mulVec]
  have hvec : S i ᵥ* A = (S*A) i := by
    funext k
    rfl
  rw [hvec, Matrix.mul_apply (M := S*A)]
  simp only [dotProduct]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [show S k j = S j k from congrArg (fun M : Mat => M j k) hs]

private theorem contract_aux (A S : Mat) (ha : Aᵀ = A) (hs : Sᵀ = S)
    (l z : Vec) (d t w : ℝ) :
    (∑ i, ∑ j, A i j *
      (t * (l i*z j + l j*z i - d*S i j) -
       (l i*l j * w + 2*z i*z j - 2*d*(S i ⬝ᵥ (A *ᵥ S j))))) =
    t * (l ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (A *ᵥ l) - d*(A*S).trace) -
      ((l ⬝ᵥ (A *ᵥ l))*w + 2*(z ⬝ᵥ (A *ᵥ z)) - 2*d*(A*S*(A*S)).trace) := by
  rw [square_sum _ _ ha hs, trace_sum _ _ hs]
  simp only [pair_sum A l z, pair_sum A z l, pair_sum A l l, pair_sum A z z, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem contract_blocks (A S : Mat) (ha : Aᵀ = A) (hs : Sᵀ = S) (l : Vec) :
    (∑ i, ∑ j, A i j * blockTerm A S l i j) =
    let r := A *ᵥ l
    let z := S *ᵥ r
    let M := A * S
    (l ⬝ᵥ r) * ((M * M).trace - M.trace ^ 2) - 2 * (z ⬝ᵥ (A *ᵥ z)) +
      2 * M.trace * (l ⬝ᵥ (A *ᵥ z)) := by
  simp only [blockTerm]
  rw [contract_aux _ _ ha hs, swap A ha (S *ᵥ (A *ᵥ l)) l]
  ring

end Connection

theorem gamma_square (X : V) (l : I → ℝ) (u : V) :
    (∑ i, ∑ j, inv X i j * ∑ k, ∑ m,
      (gamma X (fun a => l a • u) k k m * gamma X (fun a => l a • u) m i j -
       gamma X (fun a => l a • u) k j m * gamma X (fun a => l a • u) m i k)) =
    let A := (q X)⁻¹
    let S := q u
    let r := A *ᵥ l
    let z := S *ᵥ r
    let M := A * S
    ((l ⬝ᵥ r) * ((M * M).trace - M.trace ^ 2) - 2 * (z ⬝ᵥ (A *ᵥ z)) +
      2 * M.trace * (l ⬝ᵥ (A *ᵥ z))) / 4 := by
  have ha : ((q X)⁻¹)ᵀ = (q X)⁻¹ := by rw [transpose_nonsing_inv, q_symmetric]
  simp only [Connection.gamma_block, inv, ← mul_div_assoc, ← sum_div]
  rw [Connection.contract_blocks _ _ ha (q_symmetric u)]

#print axioms gamma_square
end EMKG.Physical

