import BracketCompare
import OrbitDataPotential
import StepPair
import OrbitDataPair
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}
variable {n : ℕ} {t : ℝ} {a d : Smear}
variable {F K : Phase (Grid n) → ℝ} {y : Phase (Grid n)} {A B P Q : ℝ}

def phys (κ e μ : ℝ) (a : Smear) (n : ℕ) (t : ℝ) (y : Phase (Grid n)) :=
  gen κ e μ a n t y - potential κ a n t y

theorem ready (κ μ : ℝ) (he : e ≠ 0) (a : Smear) (hf : RegularFields f)
    (hp : PeriodicFields f) (hC : 0 ≤ C) (cl : Close f τ C u) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ,
      Ready κ e μ f a n t (u n t) (phys κ e μ a n t) A B := by
  obtain ⟨A,B,hA,hB,E⟩ := fit κ μ he a hf hp hC cl
  obtain ⟨P,hP,R⟩ := potential_small κ e a hf hp cl
  refine ⟨A+P,B,by positivity,hB,?_⟩
  filter_upwards [E,R] with n H L
  intro t ht
  exact (H t ht).correct (L t ht).1 (L t ht).2

abbrev Observable := ∀ n : ℕ, ℝ → Phase (Grid n) → ℝ

def Rate (τ : ℝ) (x : ℕ → ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, |x n t| ≤ A * spacing n^2

def Pairs (τ : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) (F K : Observable) (J : ℝ → ℝ) : Prop :=
  Rate τ (fun n t => spacing n^3 * poisson raiseOmega (F n t) (K n t) (u n t) - J t)

def Regular (e τ : ℝ) (u : ∀ n : ℕ, ℝ → Phase (Grid n)) (F : Observable) : Prop :=
  ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, Good e n (F n t) (u n t)

def formal (κ e μ : ℝ) (f : Fields) (a d : Smear) (t : ℝ) :=
  symp (flow κ e μ (recast a f)) (flow κ e μ (recast d f)) t

theorem formal_rate (κ μ : ℝ) (he : e ≠ 0) (a d : Smear) (hf : RegularFields f)
    (hp : PeriodicFields f) (hC : 0 ≤ C) (cl : Close f τ C u) :
    Pairs τ u (phys κ e μ a) (phys κ e μ d) (formal κ e μ f a d) := by
  obtain ⟨A,B,hA,hB,E⟩ := ready κ μ he a hf hp hC cl
  obtain ⟨P,Q,hP,hQ,R⟩ := ready κ μ he d hf hp hC cl
  obtain ⟨L,hL,S⟩ := speed_pair κ e μ τ (recast_regular a hf) (recast_periodic a hp)
    (recast_regular d hf) (recast_periodic d hp)
  refine ⟨(2*π)^3 * (A*Q+P*B+784*A*P)+L,by positivity,?_⟩
  filter_upwards [E,R,S,spacing_limit.eventually (gt_mem_nhds zero_lt_one)] with n U V W N
  intro t ht
  have H := (U t ht).compare (V t ht) hA hP N.le
  exact (abs_sub_le _ _ _).trans ((add_le_add H (W t ht)).trans_eq (add_mul _ _ _).symm)

#print axioms formal_rate
end EMKG.Full.Algebra
