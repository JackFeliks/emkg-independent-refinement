import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spatial identities on arbitrary finite periodic orbits. Set a = 1/(2h).
A permutation may shift any coordinate of a multidimensional torus.
All sums here are unnormalized. Dividing by the number of sites preserves
the bounds. Coefficients and arrays may vary from site to site. -/

namespace Repair.Energy
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def D (T : Equiv.Perm ι) (a : ℝ) (u : ι → ℝ) (x : ι) :=
  a * (u (T x) - u (T.symm x))

def R (T : Equiv.Perm ι) (a : ℝ) (u : ι → ℝ) (x : ι) :=
  a * (u (T x) + u (T.symm x) - 2 * u x)

def F (T : Equiv.Perm ι) (a : ℝ) (u : ι → ℝ) (x : ι) :=
  2 * a * (u (T x) - u x)

def mass (u : ι → ℝ) := ∑ x, u x ^ 2

omit [Fintype ι] in
theorem difference_split (T : Equiv.Perm ι) (a : ℝ) (u : ι → ℝ) (x : ι) :
    F T a u x = D T a u x + R T a u x := by unfold F D R; ring

theorem neighbor_energy (T : Equiv.Perm ι) (a : ℝ) (u : ι → ℝ) :
    mass (D T a u) + mass (R T a u) = mass (F T a u) := by
  have hw := Equiv.sum_comp T.symm (fun x => (F T a u x)^2)
  change ∑ x, F T a u (T.symm x)^2 = ∑ x, F T a u x ^ 2 at hw
  unfold mass
  calc
    _ = ∑ x, ((F T a u x)^2 / 2 + (F T a u (T.symm x))^2 / 2) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      simp only [F, D, R, Equiv.apply_symm_apply]
      ring
    _ = _ := by
      simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, hw]
      ring

omit [Fintype ι] in
/-- At every mesh spacing this includes the Nyquist endpoint. -/
theorem wave_spatial (T : Equiv.Perm ι) (a : ℝ) (u : ι → ℝ) (x : ι) :
    D T a (D T a u) x - R T a (R T a u) x =
      2*a*(F T a u x - F T a u (T.symm x)) := by
  simp only [D, R, F, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  ring

def cross (T : Equiv.Perm ι) (s : ℝ) (u v : ι → ℝ) (x : ι) :=
  u x * v (T x) + s * v x * u (T x)

def flux (T : Equiv.Perm ι) (a s : ℝ) (c u v : ι → ℝ) :=
  ∑ x, a * (c (T x) - c x) * cross T s u v x

private theorem telescoping (T : Equiv.Perm ι) (a : ℝ) (c w : ι → ℝ) :
    (∑ x, c x * (a * w x - a * w (T.symm x))) =
      - ∑ x, a * (c (T x) - c x) * w x := by
  have hw := Equiv.sum_comp T (fun x => c x * (a * w (T.symm x)))
  simp only [Equiv.symm_apply_apply] at hw
  simp only [mul_sub, sum_sub_distrib]
  rw [← hw, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  ring

theorem centered_pair (T : Equiv.Perm ι) (a : ℝ) (c u v : ι → ℝ) :
    (∑ x, c x * (u x * D T a v x + v x * D T a u x)) =
      -flux T a 1 c u v := by
  unfold flux
  rw [← telescoping]
  apply sum_congr rfl
  intro x _
  simp only [D, cross, Equiv.apply_symm_apply]
  ring

theorem complementary_pair (T : Equiv.Perm ι) (a : ℝ) (c u v : ι → ℝ) :
    (∑ x, c x * (-(u x * R T a v x) + v x * R T a u x)) =
      flux T a (-1) c u v := by
  have ht := telescoping T a c (cross T (-1) u v)
  unfold flux
  rw [← neg_neg (∑ x, a * (c (T x) - c x) * cross T (-1) u v x), ← ht, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  simp only [R, cross, Equiv.apply_symm_apply]
  ring

private theorem two_products (x y z w s : ℝ) (hs : |s| = 1) :
    |x*y + s*z*w| ≤ (x^2 + y^2 + z^2 + w^2) / 2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, hs, one_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_nonneg (|z|-|w|),
    sq_abs x, sq_abs y, sq_abs z, sq_abs w]

theorem flux_bound (T : Equiv.Perm ι) (a s B : ℝ) (c u v : ι → ℝ)
    (hs : |s| = 1) (hB : 0 ≤ B)
    (hc : ∀ x, |a * (c (T x) - c x)| ≤ B) :
    |flux T a s c u v| ≤ B * (mass u + mass v) := by
  unfold flux
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, B * ((u x ^ 2 + v (T x) ^ 2 + v x ^ 2 + u (T x) ^ 2) / 2) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul (hc x) (two_products _ _ _ _ s hs) (abs_nonneg _) hB
    _ = _ := by
      have hu := Equiv.sum_comp T (fun x => u x ^ 2)
      have hv := Equiv.sum_comp T (fun x => v x ^ 2)
      unfold mass
      simp only [← mul_sum, div_eq_mul_inv, ← sum_mul, sum_add_distrib, hu, hv]
      ring

/-- A mixed i,j block of the exact gravitational energy calculation.
The input bound is on a first difference of the *coefficient*, never on
differences of the differentiated error arrays. -/
theorem mixed_bound (T : Equiv.Perm ι) (a B : ℝ) (c u v : ι → ℝ)
    (hB : 0 ≤ B) (hc : ∀ x, |a * (c (T x) - c x)| ≤ B) :
    |∑ x, c x * (u x * D T a v x + v x * D T a u x)| ≤
      B * (mass u + mass v) := by
  rw [centered_pair, abs_neg]
  exact flux_bound T a 1 B c u v (by simp) hB hc

theorem restoring_bound (T : Equiv.Perm ι) (a B : ℝ) (c u v : ι → ℝ)
    (hB : 0 ≤ B) (hc : ∀ x, |a * (c (T x) - c x)| ≤ B) :
    |∑ x, c x * (-(u x * R T a v x) + v x * R T a u x)| ≤
      B * (mass u + mass v) := by
  rw [complementary_pair]
  exact flux_bound T a (-1) B c u v (by simp) hB hc

/-- Charge-free constant-coefficient model of the corrected principal wave.
This is the actual energy pairing, including both forward and reverse edges. -/
theorem constant_wave (T : Equiv.Perm ι) (a c : ℝ) (w y z : ι → ℝ) :
    (∑ x, (w x * (c * D T a y x - c * R T a z x)
         + c * y x * D T a w x + c * z x * R T a w x)) = 0 := by
  have hd := centered_pair T a (fun _ => c) w y
  have hr := complementary_pair T a (fun _ => c) w z
  simp only [flux, sub_self, mul_zero, zero_mul, sum_const_zero, neg_zero] at hd hr
  have h := congrArg₂ (· + ·) hd hr
  rw [← sum_add_distrib, add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro x _
  ring

#print axioms neighbor_energy
#print axioms wave_spatial
#print axioms centered_pair
#print axioms complementary_pair
#print axioms mixed_bound
#print axioms restoring_bound
#print axioms constant_wave
end
end Repair.Energy
