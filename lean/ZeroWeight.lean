import TimeJetBase

/-! Factorial majorants for the analytic Cauchy problem. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets

def wt (R : ℝ) (n : ℕ) : ℝ := (n.factorial:ℝ) * R^n / ((n:ℝ)+1)^2

theorem wt_pos {R : ℝ} (hr : 0 < R) (n : ℕ) : 0 < wt R n := by
  unfold wt
  positivity

theorem wt_step {R : ℝ} (hr : 0 < R) (n : ℕ) :
    wt R n ≤ (4/R)*wt R (n+1) := by
  unfold wt
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  rw [← pow_succ,mul_comm (R^(n+1))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3, Nat.cast_nonneg (α:=ℝ) n]

private def tailWeight (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)^2

private theorem tail_sum (n : ℕ) : (∑ i ∈ Finset.range n, tailWeight i) ≤ 2 := by
  suffices (∑ i ∈ Finset.range n, tailWeight i) ≤ 2 - 2 / ((n:ℝ)+1) from
    this.trans (sub_le_self _ (by positivity))
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    apply (add_le_add_left ih (tailWeight n)).trans
    unfold tailWeight
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem tail_product (i j : ℕ) :
    tailWeight i * tailWeight j ≤ 2 * tailWeight (i+j) * (tailWeight i + tailWeight j) := by
  unfold tailWeight
  push_cast
  field_simp
  nlinarith [sq_nonneg ((i : ℝ) - (j : ℝ)), Nat.cast_nonneg (α:=ℝ) i, Nat.cast_nonneg (α:=ℝ) j]

private theorem wt_term {R : ℝ} (hr : 0 < R) {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * wt R i * wt R (n-i) ≤ 2 * wt R n * (tailWeight i+tailWeight (n-i)) := by
  have B : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n-i).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have E := tail_product i (n-i)
  rw [Nat.add_sub_of_le hi] at E
  calc
    _ = ((n.choose i : ℝ) * (i.factorial : ℝ) * ((n-i).factorial : ℝ)) *
        (R^i * R^(n-i)) * (tailWeight i * tailWeight (n-i)) := by
      unfold wt tailWeight
      ring
    _ = (n.factorial:ℝ) * R^n * (tailWeight i * tailWeight (n-i)) := by
      rw [B,← pow_add,Nat.add_sub_of_le hi]
    _ ≤ (n.factorial:ℝ) * R^n * (2 * tailWeight n * (tailWeight i + tailWeight (n-i))) :=
      mul_le_mul_of_nonneg_left E (by positivity)
    _ = _ := by unfold wt tailWeight; ring

theorem wt_convolution {R : ℝ} (hr : 0 < R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * wt R i * wt R (n-i)) ≤ 16 * wt R n := by
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), 2 * wt R n * (tailWeight i + tailWeight (n-i)) := by
      exact Finset.sum_le_sum fun i hi => wt_term hr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = 2 * wt R n * ((∑ i ∈ Finset.range (n+1), tailWeight i) +
        ∑ i ∈ Finset.range (n+1), tailWeight i) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      have E := Finset.sum_range_reflect tailWeight (n+1)
      rw [Nat.add_sub_cancel] at E
      rw [E]
    _ ≤ 2 * wt R n * (2+2) :=
      mul_le_mul_of_nonneg_left (add_le_add (tail_sum _) (tail_sum _))
        (mul_nonneg (by norm_num) (wt_pos hr n).le)
    _ ≤ _ := by linarith [wt_pos hr n]

theorem wt_shift_convolution {R : ℝ} (hr : 0 < R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * wt R i * wt R (n-i+1)) ≤
      16 * wt R (n+1) := by
  apply le_trans _ (wt_convolution hr (n+1))
  rw [Finset.sum_range_succ _ (n+1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) ?_
  · intro i hi
    have H := Finset.mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega]
    apply mul_le_mul_of_nonneg_right _ (wt_pos hr _).le
    apply mul_le_mul_of_nonneg_right _ (wt_pos hr _).le
    exact_mod_cast Nat.choose_le_succ n i
  · exact mul_nonneg (mul_nonneg (by positivity) (wt_pos hr _).le) (wt_pos hr _).le

theorem wt_dominate {B S η : ℝ} (hb : 0 < B) (hs : 0 < S) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ, 1 ≤ n → B*S^n*(n.factorial:ℝ) ≤ η*wt R n := by
  let M := max 1 (B/η)
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 < M := lt_of_lt_of_le (div_pos hb hη) (le_max_right _ _)
  refine ⟨4*S*M,by positivity,?_⟩
  intro n hn
  have E : B ≤ η*M^n := by
    rw [mul_comm η]
    apply (div_le_iff₀ hη).mp
    exact (le_max_right 1 _).trans (le_self_pow₀ hm (by omega))
  have J (k : ℕ) : (k:ℝ)+1 ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k]
  have F : ((n:ℝ)+1)^2 ≤ (4:ℝ)^n := calc
    _ ≤ ((2:ℝ)^n)^2 := pow_le_pow_left₀ (by positivity) (J n) _
    _ = _ := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [wt,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ η*M^n*S^n*(n.factorial:ℝ)*4^n := by gcongr
    _ = _ := by simp only [mul_pow]; ring

#print axioms wt_shift_convolution
#print axioms wt_dominate
#print axioms wt_step
#print axioms wt_convolution
end EMKG.Full.Geometry.Charged.Jets
