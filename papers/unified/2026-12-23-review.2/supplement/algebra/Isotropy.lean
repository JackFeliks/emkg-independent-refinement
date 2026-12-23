import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The anisotropy exclusion in the reduced real algebraic system.
The positive parameter P is 2z/v.  Sorting the three entries only
permutes momentum equations.  No assertion about numerical root counts.
-/
noncomputable section
namespace Midpoint

def lhs (d S P x : ℝ) : ℝ :=
  (1 + x) * (x - S / 2 - d) + P / (1 - x)

private theorem pair {d S P x y : ℝ}
    (hx : x < 1) (hy : y < x) (eq : lhs d S P x = lhs d S P y) :
    1 - d + x + y - S / 2 + P / ((1 - x) * (1 - y)) = 0 := by
  have ha := sub_pos.mpr hx
  have hb := sub_pos.mpr (hy.trans hx)
  apply (mul_eq_zero.mp (show (x - y) *
    (1 - d + x + y - S / 2 + P / ((1 - x) * (1 - y))) = 0 from ?_)).resolve_left
    (sub_pos.mpr hy).ne'
  calc
    _ = lhs d S P x - lhs d S P y := by unfold lhs; field_simp; ring
    _ = 0 := sub_eq_zero.mpr eq

private theorem nonnegative_sum {d S W z t : ℝ}
    (hd : 1 / 2 < d) (hs : -3 < S) (hw : 0 ≤ W) (ht : 0 < t)
    (eq : (W - S^2)/12 + (d - S/2)^2/2 + (d-S/2)/3 +
      (d-S/2)*S/6 + z^2/(2*t) = 0) : 0 ≤ S := by
  by_contra! h
  have h₁ : 0 < (-S) * (S + 4) := mul_pos (by linarith) (by linarith)
  have h₂ : 0 < (-S) * d := mul_pos (by linarith) (by linarith)
  have h₃ : 0 ≤ z^2/(2*t) := by positivity
  linarith only [eq,h₁,h₂,h₃,hd,hw,sq_nonneg d]

private theorem small_z {c d z : ℝ} (hc : -1 < c) (hd : d < 1)
    (hg : 0 < d - 1 - c/2)
    (sq : 4*z^2 = (d - 1 - c/2)^2 * (1-c)) : z^2 < 1/8 := by
  have h : (d - 1 - c/2)^2 < (1/2:ℝ)^2 := by
    nlinarith [mul_pos (show 0 < 1/2 - (d-1-c/2) by linarith)
      (show 0 < 1/2 + (d-1-c/2) by linarith)]
  have hs := mul_lt_mul_of_pos_left (show 1-c < 2 by linarith) (pow_pos hg 2)
  linarith only [hs,h,sq]

private theorem excess {z t : ℝ} (hz : z^2 < 1/8) (ht : 1 ≤ t) :
    3*z^2*(4-z^2)/(8*t^2) < 3/16 := by
  have hp : 0 < t := by linarith
  apply (div_lt_iff₀ (by positivity : 0 < 8*t^2)).mpr
  nlinarith [sq_nonneg (z^2)]

/-- Necessary conditions follow from the three Q equations, S and the
volume relation. No upper bound on the positive step size is used. -/
theorem ordered_isotropy (a b c d z P : ℝ)
    (ha : a < 1) (hc : -1 < c) (hab : b ≤ a) (hbc : c ≤ b)
    (hd : d < 1) (hp : 0 < P)
    (vol : P^2 = 4*z^2*(1-a)*(1-b)*(1-c))
    (eqS : (a^2+b^2+c^2-(a+b+c)^2)/12 + (d-(a+b+c)/2)^2/2 +
      (d-(a+b+c)/2)/3 + (d-(a+b+c)/2)*(a+b+c)/6 + z^2/(2*(1+z^2/4)) = 0)
    (eqab : lhs d (a+b+c) P a = lhs d (a+b+c) P b)
    (eqac : lhs d (a+b+c) P a = lhs d (a+b+c) P c)
    (eqc : lhs d (a+b+c) P c = (a^2+b^2+c^2-(a+b+c)^2)/4 +
      (d-(a+b+c)/2)^2/2 + 3*z^2*(z^2-4)/(8*(1+z^2/4)^2)) :
    a = b ∧ b = c := by
  by_cases h : c < a
  case neg => exact ⟨by linarith only [h,hab,hbc], by linarith only [h,hab,hbc]⟩
  have A := sub_pos.mpr ha
  have B := sub_pos.mpr (hab.trans_lt ha)
  have C := sub_pos.mpr (h.trans ha)
  have ac := pair ha h eqac
  have posAC := div_pos hp (mul_pos A C)
  have hd' : 1/2 < d := by linarith only [ac,posAC,hab,hc]
  have s : 0 ≤ a+b+c :=
    nonnegative_sum hd' (by linarith only [hab,hbc,hc]) (by positivity) (by positivity) eqS
  have e : b = a := by
    by_contra! ne
    have ab := pair ha (lt_of_le_of_ne hab ne) eqab
    linarith only [ab,hd,hab,hbc,s,div_pos hp (mul_pos A B)]
  subst b
  have red : P / ((1-a)*(1-c)) = d - 1 - c/2 := by linarith only [ac]
  have pos : 0 < d - 1 - c/2 := red ▸ posAC
  have scale := (div_eq_iff (mul_pos A C).ne').mp red
  have sq : 4*z^2 = (d - 1 - c/2)^2 * (1-c) := by
    apply mul_right_cancel₀ (show (1-a)^2 * (1-c) ≠ 0 by positivity)
    calc
      _ = P^2 := by rw [vol]; ring
      _ = _ := by rw [scale]; ring
  have v := excess (small_z hc hd pos sq)
    (show 1 ≤ 1 + z^2/4 by linarith only [sq_nonneg z])
  have val : P / (1 - c) = (d - 1 - c/2) * (1-a) :=
    (div_eq_iff C.ne').mpr (by rw [scale]; ring)
  have step : 3*z^2*(z^2-4)/(8*(1+z^2/4)^2) =
      -(3*z^2*(4-z^2)/(8*(1+z^2/4)^2)) := by ring
  unfold lhs at eqc
  rw [val,step] at eqc
  have bound : c^2 < 1 := by
    linarith only [mul_pos (show 0 < 1 + c by linarith only [hc]) C]
  exfalso
  linarith only [eqc,bound,v,sq_nonneg (d+c/2)]

#print axioms ordered_isotropy
end Midpoint
