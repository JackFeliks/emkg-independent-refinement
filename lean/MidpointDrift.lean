import Mathlib

/-! Conditional discrete energy comparison with a metric frozen within
each step. The constants C and D are independent inputs. Their uniformity
and the existence of the iterates must be proved for each application. -/
noncomputable section
namespace MidpointDrift

/-- Polarization in any real symmetric bilinear pairing frozen at a step. -/
theorem polarization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ a b, B a b = B b a) (x y : V) :
    B y y - B x x = 2 * B ((2 : ℝ)⁻¹ • (y + x)) (y - x) := by
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, symm x y]
  ring

variable {C D k τ T A x y : ℝ}

/-- x and y are true endpoint energies. The witnesses a and b are the
two endpoint energies evaluated in the same frozen metric. Only the
indicated directions of the two relative drift bounds are needed. -/
def Step (C D k τ x y : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ (1 + D*k)*x ∧ (1 - D*k)*y ≤ b ∧
    b - a ≤ C*k*(b + a + τ^2)

/-- Exact numerator and denominator before simplifying the growth factor. -/
theorem quotient (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ k)
    (small : (C+D)*k ≤ 1/2) (s : Step C D k τ x y) :
    y ≤ ((1+C*k)*(1+D*k)*x + C*k*τ^2) / ((1-C*k)*(1-D*k)) := by
  obtain ⟨a,b,ha,hb,h⟩ := s
  have pc : 0 < 1-C*k := by nlinarith [mul_nonneg hd hk]
  have pd : 0 < 1-D*k := by nlinarith [mul_nonneg hc hk]
  apply (le_div_iff₀ (mul_pos pc pd)).mpr
  linarith only [h, mul_le_mul_of_nonneg_left hb pc.le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+C*k by positivity)]

/-- Shift by the squared consistency scale, absorbing the forcing term. -/
theorem growth (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ k)
    (small : (C+D)*k ≤ 1/2) (hx : 0 ≤ x) (s : Step C D k τ x y) :
    y + τ^2 ≤ (x + τ^2) * Real.exp (4*(C+D)*k) := by
  have pc : 0 < 1-C*k := by nlinarith [mul_nonneg hd hk]
  have pd : 0 < 1-D*k := by nlinarith [mul_nonneg hc hk]
  have l := quotient hc hd hk small s
  have m : (1-C*k)*(1-D*k) ≥ 1/2 := by
    nlinarith only [small, show 0 ≤ C*D*k^2 by positivity]
  have p := mul_le_mul_of_nonneg_left m
    (show 0 ≤ 4*(C+D)*k*(x+τ^2) by positivity)
  have r : 0 ≤ (C+2*D)*k*τ^2 := by positivity
  refine le_trans (b := (x+τ^2)*(4*(C+D)*k+1)) ?_
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos pc pd)
  linarith only [(le_div_iff₀ (mul_pos pc pd)).mp l,p,r]

variable {E : ℕ → ℝ} {N : ℕ}

theorem gronwall (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ k)
    (small : (C+D)*k ≤ 1/2) (time : (N:ℝ)*k ≤ T)
    (nonneg : ∀ i ≤ N, 0 ≤ E i)
    (steps : ∀ i < N, Step C D k τ (E i) (E (i+1))) :
    E N + τ^2 ≤ (E 0 + τ^2) * Real.exp (4*(C+D)*T) := by
  have base := add_nonneg (nonneg 0 (Nat.zero_le _)) (sq_nonneg τ)
  have aux : ∀ i ≤ N, E i + τ^2 ≤
      (E 0 + τ^2) * Real.exp (4*(C+D)*((i:ℝ)*k)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h : i < N := hi
      refine (growth hc hd hk small (nonneg i h.le) (steps i h)).trans
        ((mul_le_mul_of_nonneg_right (ih h.le) (Real.exp_pos _).le).trans_eq ?_)
      rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
      ring_nf
  exact (aux N le_rfl).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left time (by positivity))) base)

/-- The resulting constant depends only on the initial bound, C, D and T. -/
theorem uniform (hc : 0 ≤ C) (hd : 0 ≤ D) (hk : 0 ≤ k)
    (small : (C+D)*k ≤ 1/2) (time : (N:ℝ)*k ≤ T)
    (nonneg : ∀ i ≤ N, 0 ≤ E i)
    (steps : ∀ i < N, Step C D k τ (E i) (E (i+1)))
    (initial : E 0 ≤ A*τ^2) :
    E N ≤ ((A+1)*Real.exp (4*(C+D)*T)-1)*τ^2 := by
  have g := gronwall hc hd hk small time nonneg steps
  linarith only [g,mul_le_mul_of_nonneg_right initial (Real.exp_pos (4*(C+D)*T)).le]

#print axioms polarization
#print axioms quotient
#print axioms growth
#print axioms gronwall
#print axioms uniform
end MidpointDrift
