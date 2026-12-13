import PrimaryBlocks

/-! Discrete summation by parts allows a time-dependent spatial test.
Only the endpoint sizes and discrete temporal variation of the test
enter the estimate, with spatial normalization by the number of sites. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep Physical
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
variable {κ e μ T t ε k : ℝ} {f : Fields} {n N : ℕ} {y : Phase (Grid n)}

open Repair.Midpoint (mid)
variable {x : ℕ → Phase (Grid n)}

def primaryTestSize (a : Grid n → ℝ) :=
  Real.sqrt ((∑ j, (a j)^2) / (Fintype.card (Grid n) : ℝ))

def primaryPairing (i : Option Axis) (a : Grid n → ℝ) (v : Grid n → Option Axis → ℝ) :=
  (∑ j, a j * v j i) / (Fintype.card (Grid n) : ℝ)

theorem primary_pairing_le (hv : primaryRms y ≤ ε) (i : Option Axis) (a : Grid n → ℝ) :
    |primaryPairing i a (primaryMomentum y)| ≤ primaryTestSize a * ε := by
  let m := (Fintype.card (Grid n) : ℝ)
  let v := primaryMomentum y
  let A := primaryTestSize a
  have pm : 0 < m := by unfold m; positivity
  have he := (Real.sqrt_nonneg _).trans hv
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have B : ∑ j, (v j i)^2 ≤ ε^2 * m := by
    refine le_trans (b := ∑ j, ‖v j‖^2) ?_ ((div_le_iff₀ pm).mp (Real.sqrt_le_iff.mp hv).2)
    apply Finset.sum_le_sum
    intro j _
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (v j) i) 2
  have S : ∑ j, (a j)^2 = A^2 * m := by
    unfold A primaryTestSize
    rw [Real.sq_sqrt (by positivity)]
    exact (div_mul_cancel₀ _ pm.ne').symm
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j => v j i)
  rw [S] at cs
  have D : (∑ j, a j * v j i)^2 ≤ (A * ε * m)^2 :=
    (cs.trans (mul_le_mul_of_nonneg_left B (by positivity))).trans_eq (by ring)
  change |(∑ j, a j * v j i) / m| ≤ A * ε
  rw [abs_div,abs_of_pos pm,div_le_iff₀ pm]
  exact le_of_sq_le_sq (by rw [sq_abs]; exact D) (by positivity)

def primaryTestCost (a : ℕ → Grid n → ℝ) (p q : ℕ) :=
  primaryTestSize (a q) + primaryTestSize (a p) +
    ∑ r ∈ Finset.Ico p q, primaryTestSize (a (r+1) - a r)

def primaryWork (κ e μ k : ℝ) (x : ℕ → Phase (Grid n)) (i : Option Axis)
    (a : ℕ → Grid n → ℝ) (p q : ℕ) :=
  ∑ r ∈ Finset.Ico p q,
    k * primaryPairing i (a r) (primaryForce κ e μ (mid (x (r+1)) (x r)))

theorem primary_by_parts (i : Option Axis) (a : ℕ → Grid n → ℝ) {p q : ℕ}
    (hp : p ≤ q) (hq : q ≤ N)
    (step : ∀ r < N, Update (moves n) (spacing n) κ e μ k (x r) (x (r+1))) :
    primaryWork κ e μ k x i a p q =
      primaryPairing i (a q) (primaryMomentum (x q)) -
      primaryPairing i (a p) (primaryMomentum (x p)) -
      ∑ r ∈ Finset.Ico p q, primaryPairing i (a (r+1) - a r) (primaryMomentum (x (r+1))) := by
  let w (r : ℕ) := primaryPairing i (a r) (primaryMomentum (x r))
  have D : ∑ r ∈ Finset.Ico p q, (w (r+1) - w r) = w q - w p := by
    rw [Finset.sum_Ico_eq_sub _ hp,Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  change _ = w q - w p - _
  rw [← D,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have H := step r ((Finset.mem_Ico.mp hr).2.trans_le hq)
  unfold w primaryPairing
  rw [← mul_div_assoc,← sub_div,← sub_div,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm k,primary_step H,Pi.sub_apply]
  ring

theorem PrimaryTrack.weak (R : PrimaryTrack κ e μ k ε N x)
    (step : ∀ r < N, Update (moves n) (spacing n) κ e μ k (x r) (x (r+1)))
    (i : Option Axis) (a : ℕ → Grid n → ℝ) {p q : ℕ} (hp : p ≤ q) (hq : q ≤ N) :
    |primaryWork κ e μ k x i a p q| ≤ primaryTestCost a p q * ε := by
  rw [primary_by_parts i a hp hq step,primaryTestCost,add_mul,add_mul,Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    (primary_pairing_le (R.nodes q hq) i (a q))
    (primary_pairing_le (R.nodes p (hp.trans hq)) i (a p)))) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro r hr
  exact primary_pairing_le (R.nodes (r+1) (le_trans (Finset.mem_Ico.mp hr).2 hq)) i _

#print axioms primary_pairing_le
#print axioms primary_by_parts
#print axioms PrimaryTrack.weak
end EMKG.Full.Geometry.Charged.Jets.Cauchy
