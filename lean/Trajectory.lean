import Iteration
import StagePower
import Midpoint

/-! Conditional tracking of EMKG midpoint trajectories in the observed norm.
The numerical and comparison sequences are inputs. In particular, existence
of a branch with the prescribed bounds is a separate question. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 110000

/-- The first path is an exact midpoint step. The reference secant velocity
`d` may differ from its own canonical midpoint velocity `b`. -/
def StepData {G : Type} [Fintype G] (T : Shifts G) (h κ e μ L : ℝ)
    (x y u v : Phase G) (k M : ℝ) : Prop :=
  ∃ a b d : Phase G, y-x = k • a ∧ v-u = k • d ∧
    Canonical (H T h κ e μ) omega (mid y x) a ∧
    Canonical (H T h κ e μ) omega (mid v u) b ∧
    ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v u) 0) L ∧
    (∀ i, ‖J T h i d‖ ≤ L) ∧ (∀ i, ‖J T h i a‖ ≤ L) ∧
    defectSq T h (d-b) ≤ M

/-- Uniform equivalence and one-step growth with constants chosen before the grid. -/
def OneStep (U : Region) (κ e μ L η c B K W D : ℝ) : Prop :=
  (∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (x u : Phase G),
    |h| ≤ η → Inside T h U x → Inside T h U u →
    c * defectSq T h (x-u) ≤ val T h κ e μ K W x u ∧
    val T h κ e μ K W x u ≤ B * defectSq T h (x-u)) ∧
  ∀ {G : Type} [Fintype G] (T : Shifts G) (h k M : ℝ) (x y u v : Phase G),
    |h| ≤ η → h ≠ 0 → e ≠ 0 → 0 ≤ k → Commuting T →
    Inside T h U x → Inside T h U y → Inside T h U u → Inside T h U v →
    StepData T h κ e μ L x y u v k M →
    val T h κ e μ K W y v - val T h κ e μ K W x u ≤
      k*D*(defectSq T h (x-u) + defectSq T h (y-v) + M)

/-- Every node has order two in the observed root mean square, provided
the initial error and the defect of each comparison step have that order. -/
theorem tracking {U : Region} {κ e μ L η c B K W D A P t : ℝ}
    (one : OneStep U κ e μ L η c B K W D)
    (hc : 0 < c) (hB : 0 ≤ B) (hD : 0 ≤ D) (hA : 0 ≤ A) (hP : 0 ≤ P)
    {G : Type} [Fintype G] [Nonempty G] (T : Shifts G) (h k : ℝ) (N : ℕ)
    (x u : ℕ → Phase G)
    (sh : |h| ≤ η) (hh : h ≠ 0) (he : e ≠ 0) (hk : 0 ≤ k) (comm : Commuting T)
    (small : k*(D/c + D*P) ≤ 1/2) (time : (N:ℝ)*k ≤ t)
    (hx : ∀ i ≤ N, Inside T h U (x i)) (hu : ∀ i ≤ N, Inside T h U (u i))
    (initial : defectSq T h (x 0-u 0) ≤ A*(Fintype.card G:ℝ)*(h^2+k^2)^2)
    (steps : ∀ i < N, StepData T h κ e μ L (x i) (x (i+1)) (u i) (u (i+1)) k
      (P*(Fintype.card G:ℝ)*(h^2+k^2)^2)) :
    ∀ i ≤ N, Real.sqrt (defectSq T h (x i-u i)/(Fintype.card G:ℝ)) ≤
      rmsFactor c B D A P t * (h^2+k^2) := by
  have hn : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have eqv (i : ℕ) (hi : i ≤ N) := one.1 T h (x i) (u i) sh (hx i hi) (hu i hi)
  refine iterate_rms_all (E := fun i => val T h κ e μ K W (x i) (u i))
    (F := fun i => defectSq T h (x i-u i)) (τ := h^2+k^2)
    hc hB hD hk hA hP hn (by positivity) small time ?_
    (fun i hi => (eqv i hi).1) (eqv 0 (Nat.zero_le _)).2 initial ?_
  · intro i _
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro i hi
  exact one.2 T h k _ (x i) (x (i+1)) (u i) (u (i+1)) sh hh he hk comm
    (hx i hi.le) (hx (i+1) hi) (hu i hi.le) (hu (i+1) hi) (steps i hi)

#print axioms StepData
#print axioms OneStep
#print axioms tracking
end EMKG.Full.PositiveStep
