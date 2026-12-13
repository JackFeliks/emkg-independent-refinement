import Pairing

/-! Lift the cutoff pairing before separating the principal term. The
directional flux is the compression of the full product S B, so the
calculation never replaces this operator by the product of two
compressions. The ambient Hilbert space can have infinite dimension. -/

noncomputable section
namespace EMKG.Uniform
open Finset
set_option maxHeartbeats 2600000

variable {H Y : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (E : H →L[ℝ] Y) (P : Y →L[ℝ] H) (J : H →L[ℝ] H) (S : Y →L[ℝ] Y)
  (B : Fin 3 → Y →L[ℝ] Y) (D : Fin 3 → H →L[ℝ] H)

/-- The coefficient product is formed in Y before restriction to H. -/
def compressedFlux (b : Y →L[ℝ] Y) : H →L[ℝ] H := P.comp (S.comp (b.comp E))

def principalSum (w : H) : Y := ∑ a : Fin 3, B a (E (D a w))

theorem lift_power (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (z : H) (v : Y) :
    inner ℝ (P (S (E z))) (J (P v)) = inner ℝ (S (E z)) (E (J (P v))) :=
  adj _ _

theorem adjoint_lift (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (cut : ∀ u v, inner ℝ u (J v) = inner ℝ (J u) v) (z : H) (v : Y) :
    inner ℝ (P (S (E z))) (J (P v)) = inner ℝ (E (J (P (S (E z))))) v := by
  rw [cut,real_inner_comm (P v),adj,real_inner_comm v]

theorem flux_symmetric (b : Y →L[ℝ] Y)
    (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (sym : ∀ u v, inner ℝ u (S (b v)) = inner ℝ (S (b u)) v) (u v : H) :
    inner ℝ u (compressedFlux E P S b v) = inner ℝ (compressedFlux E P S b u) v := by
  change inner ℝ u (P (S (b (E v)))) = inner ℝ (P (S (b (E u)))) v
  rw [real_inner_comm _ u,adj,real_inner_comm _ (S (b (E v))),sym,adj]

theorem multiply_first (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (symS : ∀ u v, inner ℝ (S u) v = inner ℝ u (S v))
    (sym : ∀ a u v, inner ℝ u (S (B a v)) = inner ℝ (S (B a u)) v)
    (w : H) :
    inner ℝ (S (E w)) (principalSum E B D w) =
      ∑ a : Fin 3, inner ℝ (compressedFlux E P S (B a) w) (D a w) := by
  rw [principalSum,inner_sum]
  refine sum_congr rfl fun a _ => ?_
  change inner ℝ (S (E w)) (B a (E (D a w))) = inner ℝ (P (S (B a (E w)))) (D a w)
  rw [symS,sym,adj]

/-- At scale m the first factor costs 1/m and the second costs m. The
difference on the left is evaluated without any padding of H. -/
theorem principal_removal (z : H) {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (cut : ∀ u v, inner ℝ u (J v) = inner ℝ (J u) v)
    (symS : ∀ u v, inner ℝ (S u) v = inner ℝ u (S v))
    (sym : ∀ a u v, inner ℝ u (S (B a v)) = inner ℝ (S (B a u)) v)
    (comm : ‖E (J (P (S (E z)))) - S (E (J z))‖ ≤ c/m*‖z‖)
    (growth : ‖principalSum E B D (J z)‖ ≤ c*m*‖z‖) :
    |inner ℝ (P (S (E z))) (J (P (principalSum E B D (J z)))) -
      (∑ a : Fin 3, inner ℝ (compressedFlux E P S (B a) (J z)) (D a (J z)))| ≤
      c^2*‖z‖^2 := by
  rw [adjoint_lift E P J S adj cut,← multiply_first E P S B D adj symS sym,← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul comm growth (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

/-- A convenient sufficient growth test using the sum of three operator
norms and a frequency bound on the differentiated slots. -/
theorem principal_growth (z : H) {m c : ℝ} (hm : 0 < m)
    (iso : ∀ w, ‖E w‖ ≤ ‖w‖)
    (db : ∀ a, ‖D a (J z)‖ ≤ 2*m*‖z‖) (cb : 2 * ∑ a, ‖B a‖ ≤ c) :
    ‖principalSum E B D (J z)‖ ≤ c*m*‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, ‖B a‖ * (2*m*‖z‖) := sum_le_sum fun a _ =>
      ((B a).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((iso _).trans (db a)) (norm_nonneg _))
    _ = (2 * ∑ a, ‖B a‖) * m * ‖z‖ := by rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb hm.le) (norm_nonneg _)

theorem full_power (z : H) (rest : Y) {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (adj : ∀ y h, inner ℝ (P y) h = inner ℝ y (E h))
    (cut : ∀ u v, inner ℝ u (J v) = inner ℝ (J u) v)
    (symS : ∀ u v, inner ℝ (S u) v = inner ℝ u (S v))
    (sym : ∀ a u v, inner ℝ u (S (B a v)) = inner ℝ (S (B a u)) v)
    (comm : ‖E (J (P (S (E z)))) - S (E (J z))‖ ≤ c/m*‖z‖)
    (growth : ‖principalSum E B D (J z)‖ ≤ c*m*‖z‖)
    (ibp : (∑ a : Fin 3, inner ℝ (compressedFlux E P S (B a) (J z)) (D a (J z))) ≤
      c*‖J z‖^2)
    (contract : ‖J z‖ ≤ ‖z‖)
    (mult : ‖E (J (P (S (E z))))‖ ≤ c*‖z‖) (rem : ‖rest‖ ≤ c*‖z‖) :
    inner ℝ (P (S (E z))) (J (P (principalSum E B D (J z) + rest))) ≤
      (c+2*c^2)*‖z‖^2 := by
  have top := ibp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) contract 2) hc)
  have err := (le_abs_self _).trans
    (principal_removal E P J S B D z hm hc adj cut symS sym comm growth)
  have tail : inner ℝ (P (S (E z))) (J (P rest)) ≤ c^2*‖z‖^2 := by
    rw [adjoint_lift E P J S adj cut]
    exact (real_inner_le_norm _ _).trans
      ((mul_le_mul mult rem (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [map_add,map_add,inner_add_right]
  linarith only [top,err,tail]

#print axioms lift_power
#print axioms adjoint_lift
#print axioms flux_symmetric
#print axioms multiply_first
#print axioms principal_removal
#print axioms principal_growth
#print axioms full_power
end EMKG.Uniform
