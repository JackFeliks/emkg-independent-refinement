import PositiveGrid
import TubeFromSpeed
import Radius
import Reconstruct

/-! A conditional joint limit on the full observation norm. The initial ball
and speed conditions are local in time. No future membership in the region,
postulated positive inequality or error bound on evolved matter is required. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {G : Type} [Fintype G]

def ExactStep (T : Shifts G) (h κ e μ k V : ℝ) (x y : Phase G) : Prop :=
  ∃ a : Phase G, y-x = k • a ∧ Canonical (H T h κ e μ) omega (mid y x) a ∧
    ∀ i, ‖J T h i a‖ ≤ V

def charge (T : Shifts G) (h e : ℝ) (x : Phase G) :=
  Repair.Midpoint.Gauge.density T h e x.2

theorem charge_step {T : Shifts G} {h κ e μ k V : ℝ} {x y : Phase G}
    (comm : Commuting T) (hh : h ≠ 0) (step : ExactStep T h κ e μ k V x y) :
    charge T h e y = charge T h e x := by
  obtain ⟨a,dy,hw,_⟩ := step
  exact Repair.Midpoint.Gauge.canonicalConservation T h e k _ x.2 y.2 a.2
    (matter_canonical hw)
    (Repair.Midpoint.Gauge.repairedInvariant T comm h e hh _ _) (congrArg Prod.snd dy)

/-- The reference f is supplied by the application, as is the numerical branch x.
The time radius profiles and the observed derivative bounds are reference-only. -/
structure Run (U : Region) (κ e μ L H0 H1 A t ρ Λ : ℝ) (T : Shifts G) (h k : ℝ)
    (N : ℕ) (x : ℕ → Phase G) (f : ℝ → Phase G) : Prop where
  hh : h ≠ 0
  hk : 0 ≤ k
  comm : Commuting T
  time : (N:ℝ)*k ≤ t
  buffer : BufferAt U T h (f 0) ρ
  init : ∀ i, ‖J T h i (x 0 - f 0)‖ ≤ ρ/2
  start : defectSq T h (x 0 - f 0) ≤ A*(Fintype.card G:ℝ)*(h^2+k^2)^2
  numerical : ∀ n < N, ExactStep T h κ e μ k (L+H1) (x n) (x (n+1))
  reference : ∀ n < N, RadiusProfile T h κ e μ (f (n*k)) (f ((n+1:ℕ)*k)) k L H0 H1
  smooth : ∀ n < N, ∃ d : G → ℝ → Jet,
    (∀ i s, s ∈ Icc (n*k) (n*k+k) →
      HasDerivWithinAt (fun z => J T h i (f z)) (d i s) (Icc (n*k) (n*k+k)) s) ∧
    ∀ i s, s ∈ Icc (n*k) (n*k+k) → ‖d i s - d i (n*k)‖ ≤ Λ*|s-n*k|

def ControlOnCells (T : Shifts G) (h k e ε : ℝ) (N : ℕ)
    (x : ℕ → Phase G) (f : ℝ → Phase G) : Prop :=
  (∀ i ≤ N, observedRms T h (x i - f (i*k)) ≤ ε ∧
    charge T h e (x i) = charge T h e (x 0)) ∧
  ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
    observedRms T h (affine θ (x i) (x (i+1)) - f (i*k+θ*k)) ≤ ε

theorem spacetime (U : Region) (κ e μ L H0 H1 A t ρ Λ : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hL : 0 ≤ L) (h0 : 0 ≤ H0) (h1 : 0 ≤ H1) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (short : t*(L+H1) ≤ ρ/2) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ Z ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (T : Shifts I) (h k : ℝ) (N : ℕ)
      (x : ℕ → Phase I) (f : ℝ → Phase I),
      |h| ≤ η → k ≤ δ → Run U κ e μ L H0 H1 A t ρ Λ T h k N x f →
      ControlOnCells T h k e (Z*(h^2+k^2)) N x f := by
  obtain ⟨η,δ,Z,hη,hδ,hZ,est⟩ :=
    positive_nodes U κ e μ (L+H1) A ((H0+2*H1)^2) t hκ hp ht hA (sq_nonneg _)
  refine ⟨η,min δ 1,Z+Λ/2,hη,lt_min hδ zero_lt_one,by positivity,?_⟩
  intro I _ _ T h k N x f sh sk data
  let u := fun n : ℕ => f (n*k)
  have ue : u 0 = f 0 := by simp [u]
  have steps (n : ℕ) (hn : n < N) : StepData T h κ e μ (L+H1) (x n) (x (n+1))
      (u n) (u (n+1)) k ((H0+2*H1)^2*(Fintype.card I:ℝ)*(h^2+k^2)^2) := by
    obtain ⟨a,dy,ha,fa⟩ := data.numerical n hn
    exact radius_step data.hk (le_trans sk (min_le_right _ _)) hL h0 h1
      (data.reference n hn) dy ha fa
  have pos := add_nonneg hL h1
  have span := (mul_le_mul_of_nonneg_right data.time pos).trans short
  obtain ⟨hx,hu⟩ := inside_of_speed (x := x) (u := u) (δ := ρ)
    (by rw [ue]; exact data.buffer) (by rw [ue]; exact data.init) pos data.hk span steps
  have nodes := est T h k N x u sh data.hh he data.hk (le_trans sk (min_le_left _ _))
    data.comm data.time hx hu (by rw [ue]; exact data.start) steps
  constructor
  · intro i hi
    constructor
    · exact (nodes i hi).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ Λ/2)) (by positivity))
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (charge_step data.comm data.hh (data.numerical i hi)).trans (ih (Nat.le_of_succ_le hi))
  intro i hi θ hθ
  obtain ⟨d,hd,lip⟩ := data.smooth i hi
  have right : observedRms T h (x (i+1) - f (i*k+k)) ≤ Z*(h^2+k^2) := by
    simpa only [u, Nat.cast_succ, add_mul, one_mul, observedRms] using nodes (i+1) hi
  have interp := reconstruct_precise T h k (i*k) θ Z Λ (x i) (x (i+1)) f d
    data.hk hθ hΛ hd lip (nodes i hi.le) right
  refine interp.trans ?_
  have sharp : 2*θ*(1-θ) ≤ 1/2 := by nlinarith only [sq_nonneg (θ-1/2)]
  linarith only [mul_le_mul_of_nonneg_right sharp (show 0 ≤ Λ*k^2 by positivity),
    show 0 ≤ Λ*h^2 by positivity]

#print axioms charge_step
#print axioms spacetime
end EMKG.Full.PositiveStep
