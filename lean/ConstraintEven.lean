import ConstraintMonitor
import ConstraintSquare
import ConstraintInitialRates

/-! No assumption that the spatial integral is analytic. At the first
possible nonzero order the even derivative measures an integral of squares. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}


def PrimaryFlat (f : Fields) (n : ℕ) : Prop :=
  Flat n (πN f) ∧ ∀ i, Flat n (πB f i)

theorem monitor_even (hf : RegularFields f) (n : ℕ) (h : PrimaryFlat f n) :
    iteratedDeriv (2*n) (monitor f) 0 =
      spatialIntegral (fun z => ((2*n).choose n : ℝ) * jetPower f n z) 0 := by
  have P := πN_smooth hf
  have Q := πB_smooth hf
  have A := P.mul P
  have B (i : Axis) := (Q i).mul (Q i)
  rw [monitor,spatialIntegral_iterated (squares_smooth P Q)]
  apply integral_slice
  intro x
  unfold jetPower squares
  rw [D_add_scalar ((A.add (B 0)).add (B 1)) (B 2),
    D_add_scalar (A.add (B 0)) (B 1),D_add_scalar A (B 0)]
  simp only [square_even P n h.1 x,square_even (Q 0) n (h.2 0) x,
    square_even (Q 1) n (h.2 1) x,square_even (Q 2) n (h.2 2) x]
  ring

theorem monitor_step (hf : RegularFields f) (hp : PeriodicFields f) (n : ℕ)
    (h : PrimaryFlat f n) :
    iteratedDeriv (2*n) (monitor f) 0 = 0 ↔ PrimaryFlat f (n+1) := by
  rw [monitor_even hf n h]
  constructor
  · intro hx
    have H := jetPower_zero hf hp n hx
    refine ⟨?_,fun i => ?_⟩
    · intro k hk x
      by_cases c : k = n
      · subst k; exact (H x).1
      · exact h.1 k (by omega) x
    · intro k hk x
      by_cases c : k = n
      · subst k; exact (H x).2 i
      · exact h.2 i k (by omega) x
  · intro a
    apply integral_zero_slice
    intro x
    have Z : jetPower f n (0,x) = 0 :=
      (squares_zero _ _ _).mpr ⟨a.1 n (by omega) x,fun i => a.2 i n (by omega) x⟩
    rw [Z,mul_zero]

theorem even_iff (hf : RegularFields f) (hp : PeriodicFields f) :
    (∀ n, iteratedDeriv (2*n) (monitor f) 0 = 0) ↔ ∀ k, PrimaryFlat f k := by
  constructor
  · intro E k
    induction k with
    | zero =>
      exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih => exact (monitor_step hf hp k ih).mp (E k)
  · intro H n
    exact (monitor_step hf hp n (H n)).mpr (H (n+1))

variable {b : Fields}

theorem monitor_initial (h : ChargedEndpoint b f T) :
    monitor f 0 = 0 ∧ iteratedDeriv 2 (monitor f) 0 = 0 := by
  have K : PrimaryFlat f 1 :=
    ⟨fun k hk => (primary_two h).1 k (by omega),fun i k hk => (primary_two h).2 i k (by omega)⟩
  refine ⟨?_,(monitor_step h.hf h.hp 1 K).mpr (primary_two h)⟩
  apply integral_zero_slice
  intro x
  exact (squares_zero _ _ _).mpr (h.init x).2

/-- The first unverified even coefficient measures all four gravitational
rates with no cancellation and no remaining gauge-driver correction. -/
theorem monitor_fourth (h : ChargedEndpoint b f T) :
    iteratedDeriv 4 (monitor f) 0 =
      spatialIntegral (fun z => 6 * squares (D 1 (H 1 2 1 f))
        (fun i => D 1 (M 1 2 f i)) z) 0 := by
  refine (monitor_even h.hf 2 (primary_two h)).trans ?_
  apply integral_slice
  intro x
  have C : (2*2).choose 2 = 6 := by decide
  simp only [C,jetPower,squares,(primary_second h x).1,(primary_second h x).2]
  norm_num

#print axioms monitor_fourth
#print axioms even_iff

end ADM

end EMKG.Full.Geometry.Charged.Jets
