import PrimaryRms

/-! The force here is the derivative of the full gauge-fixed lattice
Hamiltonian against a lapse or shift perturbation. Summing the exact
midpoint equation in time gives a strong spatial estimate on its integral.
The physical ADM generators are treated separately. -/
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
open Repair.Midpoint.Gauge (pairing dot)
open scoped RealInnerProductSpace
variable {x : ℕ → Phase (Grid n)}

def primaryVariation (j : Grid n) (i : Option Axis) : Phase (Grid n) :=
  ((fun l => if l = j then EuclideanSpace.single (primarySlot i) (1:ℝ) else 0,0),0)

def primaryForce (κ e μ : ℝ) (y : Phase (Grid n)) (j : Grid n) (i : Option Axis) : ℝ :=
  -deriv (fun s : ℝ => Full.H (moves n) (spacing n) κ e μ (y+s • primaryVariation j i)) 0

theorem primary_omega (a : Phase (Grid n)) (j : Grid n) (i : Option Axis) :
    omega a (primaryVariation j i) = -primaryMomentum a j i := by
  simp [omega,primaryVariation,pairing,dot,primaryMomentum]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.inner_single_right]
  · intro l _ h
    simp [h]
  · simp

theorem primary_step {u v : Phase (Grid n)}
    (step : Update (moves n) (spacing n) κ e μ k u v) (j : Grid n) (i : Option Axis) :
    k * primaryForce κ e μ (mid v u) j i =
      primaryMomentum v j i - primaryMomentum u j i := by
  obtain ⟨a,E,D⟩ := step
  unfold primaryForce
  rw [(D (primaryVariation j i)).deriv,primary_omega,neg_neg]
  change primaryMomentum (k • a) j i = primaryMomentum (v-u) j i
  rw [E]

def primaryIntegral (κ e μ k : ℝ) (x : ℕ → Phase (Grid n))
    (p q : ℕ) (j : Grid n) (i : Option Axis) : ℝ :=
  ∑ r ∈ Finset.Ico p q, k * primaryForce κ e μ (mid (x (r+1)) (x r)) j i

theorem primary_integral {p q : ℕ} (hp : p ≤ q) (hq : q ≤ N)
    (step : ∀ r < N, Update (moves n) (spacing n) κ e μ k (x r) (x (r+1))) :
    primaryIntegral κ e μ k x p q = primaryMomentum (x q) - primaryMomentum (x p) := by
  funext j i
  let v (r : ℕ) := primaryMomentum (x r) j i
  calc
    _ = ∑ r ∈ Finset.Ico p q, (v (r+1)-v r) := Finset.sum_congr rfl fun r h =>
      primary_step (step r ((Finset.mem_Ico.mp h).2.trans_le hq)) j i
    _ = v q - v p := by
      rw [Finset.sum_Ico_eq_sub _ hp,Finset.sum_range_sub,Finset.sum_range_sub]
      ring

structure PrimaryTrack (κ e μ k ε : ℝ) (N : ℕ) (x : ℕ → Phase (Grid n)) : Prop where
  nodes : ∀ r ≤ N, primaryRms (x r) ≤ ε
  cells : ∀ r < N, ∀ θ ∈ Icc (0:ℝ) 1, primaryRms (affine θ (x r) (x (r+1))) ≤ ε
  blocks : ∀ p q : ℕ, p ≤ q → q ≤ N →
    primaryIntegral κ e μ k x p q = primaryMomentum (x q) - primaryMomentum (x p) ∧
    primaryNorm (primaryIntegral κ e μ k x p q) ≤ 2*ε

theorem primary_track (hT : 0 < T) (hN : 0 < N) (P : ConstraintsOn κ e μ T f)
    (step : ∀ i < N, Update (moves n) (spacing n) κ e μ (T/(N:ℝ)) (x i) (x (i+1)))
    (ctrl : ControlOnCells (moves n) (spacing n) (T/(N:ℝ)) e ε N x (samplePhase f n)) :
    PrimaryTrack κ e μ (T/(N:ℝ)) ε N x := by
  let k := T/(N:ℝ)
  have hk : 0 < k := by unfold k; positivity
  have mem (r : ℕ) (hr : r ≤ N) : (r:ℝ)*k ∈ Icc 0 T := by
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r:ℝ) ≤ N)
      hk.le).trans_eq ?_⟩
    exact mul_div_cancel₀ _ (by positivity)
  have nodes (r : ℕ) (hr : r ≤ N) : primaryRms (x r) ≤ ε :=
    primary_rms (fun j => (P.actual _ (mem r hr) j).2.1) (ctrl.1 r hr).1
  refine ⟨nodes,?_,?_⟩
  · intro r hr θ hθ
    have H : (r:ℝ)*k + θ*k ∈ Icc 0 T := by
      refine ⟨add_nonneg (mem r hr.le).1 (mul_nonneg hθ.1 hk.le),?_⟩
      have A := (mem (r+1) hr).2
      rw [Nat.cast_succ,add_mul,one_mul] at A
      exact (add_le_add_right (mul_le_of_le_one_left hk.le hθ.2) _).trans A
    exact primary_rms (fun j => (P.actual _ H j).2.1) (ctrl.2 r hr θ hθ)
  · intro p q hp hq
    have eq := primary_integral hp hq step
    exact ⟨eq,eq.symm ▸ primary_diff _ _ (nodes p (hp.trans hq)) (nodes q hq)⟩

#print axioms primary_omega
#print axioms primary_step
#print axioms primary_integral
#print axioms primary_track
end EMKG.Full.Geometry.Charged.Jets.Cauchy
