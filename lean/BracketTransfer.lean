import BracketInverse
import QuantumPoisson

/-! No H⁴ bootstrap. Apply the observation inverse bound twice, and use
the primitive work estimate for each of the two cross terms. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

open PreQ
variable {u v : Phase G} {F K : Phase G → ℝ} {a b C L M : ℝ}

def W (T : Shifts G) (h : ℝ) (v : Phase G) := √(defectSq T h v)
def err (F : Phase G → ℝ) (u v : Phase G) := field raiseOmega F u - field raiseOmega F v
def weak (T : Shifts G) (h L : ℝ) (F : Phase G → ℝ) (u v : Phase G) : Prop :=
  ∀ w, |omega (err F u v) w| ≤ L * W T h w

theorem W_nonneg (v : Phase G) : 0 ≤ W T h v := Real.sqrt_nonneg _

theorem W_le (v : Phase G) (hp : 0 < h) (hs : h ≤ 1) :
    h * W T h v ≤ 28 * √(raw v) := by
  have E := Real.sqrt_le_sqrt (inverse_observation (T:=T) v hp hs)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 784),
    show √(784:ℝ) = 28 by norm_num] at E
  exact E

theorem dual_estimate {r : Phase G} (hp : 0 < h) (hs : h ≤ 1) (hl : 0 ≤ L)
    (Q : ∀ w, |omega r w| ≤ L * W T h w) : h^2 * W T h r ≤ 784 * L := by
  have U : raw r ≤ L * W T h (dual r) :=
    (dual_lower r).trans ((le_abs_self _).trans (Q _))
  have D := W_le (T:=T) (dual r) hp hs
  rw [raw_dual] at D
  have P : h * √(raw r) ≤ 28 * L := by
    rcases (Real.sqrt_nonneg (raw r)).eq_or_lt with E|E
    · rw [← E,mul_zero]; positivity
    apply le_of_mul_le_mul_right _ E
    calc
      _ = h * raw r := by rw [mul_assoc,Real.mul_self_sqrt (raw_nonneg _)]
      _ ≤ h * (L * W T h (dual r)) := mul_le_mul_of_nonneg_left U hp.le
      _ = L * (h * W T h (dual r)) := by ring
      _ ≤ L * (28 * √(raw r)) := mul_le_mul_of_nonneg_left D hl
      _ = _ := by ring
  linarith only [mul_le_mul_of_nonneg_left (W_le (T:=T) r hp hs) hp.le, P]

theorem weak_bound (hp : 0 < h) (hs : h ≤ 1) (hl : 0 ≤ L)
    (Q : weak T h L F u v) : h^2 * W T h (err F u v) ≤ 784 * L := by
  exact dual_estimate hp hs hl Q

def bracket (F K : Phase G → ℝ) (v : Phase G) : ℝ :=
  poisson raiseOmega F K v / Fintype.card G

theorem pairing_change {p q P Q₀ : Phase G} (hp : 0 < h) (hs : h ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Q : ∀ w, |omega (p-P) w| ≤ a*h^2*√(Fintype.card G : ℝ) * W T h w)
    (R : ∀ w, |omega (q-Q₀) w| ≤ b*h^2*√(Fintype.card G : ℝ) * W T h w)
    (hf : W T h P ≤ L*√(Fintype.card G : ℝ))
    (hk : W T h Q₀ ≤ M*√(Fintype.card G : ℝ)) [Nonempty G] :
    |omega p q / (Fintype.card G : ℝ) - omega P Q₀ / (Fintype.card G : ℝ)| ≤ (a*M + b*L + 784*a*b)*h^2 := by
  let n : ℝ := Fintype.card G
  have hn : 0 < n := by unfold n; positivity
  have Z : W T h (q-Q₀) ≤ 784*b*√n := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    exact (dual_estimate hp hs (by positivity) R).trans (le_of_eq (by unfold n; ring))
  have A := (Q Q₀).trans (mul_le_mul_of_nonneg_left hk (by positivity))
  have B := (R P).trans (mul_le_mul_of_nonneg_left hf (by positivity))
  have D := (Q (q-Q₀)).trans (mul_le_mul_of_nonneg_left Z (by positivity))
  have I : omega p q - omega P Q₀ =
      (omega (p-P) Q₀ -
        omega (q-Q₀) P) + omega (p-P) (q-Q₀) := by
    simp only [omega_sub,omega_sub_snd]
    rw [skew q P,
      skew Q₀ P]
    ring
  rw [← sub_div,I,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add A B)) D |>.trans ?_)
  change a*h^2*√n*(M*√n) + b*h^2*√n*(L*√n) + a*h^2*√n*(784*b*√n) ≤
    (a*M+b*L+784*a*b)*h^2*n
  apply le_of_eq
  conv => rhs; arg 2; rw [← Real.sq_sqrt hn.le]
  ring

theorem bracket_change (hp : 0 < h) (hs : h ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (Q : weak T h (a*h^2*√(Fintype.card G : ℝ)) F u v)
    (R : weak T h (b*h^2*√(Fintype.card G : ℝ)) K u v)
    (hf : W T h (field raiseOmega F v) ≤ L*√(Fintype.card G : ℝ))
    (hk : W T h (field raiseOmega K v) ≤ M*√(Fintype.card G : ℝ)) [Nonempty G] :
    |bracket F K u - bracket F K v| ≤ (a*M + b*L + 784*a*b)*h^2 := by
  rw [bracket,bracket,poisson_eq,poisson_eq]
  exact pairing_change hp hs ha hb Q R hf hk

#print axioms pairing_change
#print axioms bracket_change
end EMKG.Full.Algebra
