import LatticeJet

/-! Independent storage of jet slots with the linear increment J a.
The exact defect identity includes arbitrary per-step storage errors.
The canonical phase update is unchanged. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative
open Repair.Midpoint (mid Plane)
open Repair.Midpoint.Gauge (Shifts Edges ForwardCommutes turn turnCommutes step edge
  covariant rawCurl magnetic)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
namespace Lattice
variable {G : Type} {T : Shifts G} {h k κ e μ : ℝ}

variable [Fintype G] {N : ℕ} {x a : ℕ → Phase G}

def increment (T : Shifts G) (h k : ℝ) (a : Phase G) : G → Jet :=
  fun i => k • J T h i a

theorem lift_sub {x y a : Phase G} (step : y - x = k • a) :
    lift T h y - lift T h x = increment T h k a := by
  funext i
  simp only [lift,slots,Pi.sub_apply,add_sub_add_left_eq_sub,← map_sub,step,map_smul]
  rfl

theorem lift_affine (T : Shifts G) (h θ : ℝ) (x y : Phase G) :
    lift T h (affine θ x y) = (1-θ) • lift T h x + θ • lift T h y := by
  funext i
  simp only [lift,slots,affine,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  module

theorem lift_mid (T : Shifts G) (h : ℝ) (x y : Phase G) :
    lift T h (mid y x) = mid (lift T h y) (lift T h x) := by
  funext i
  simp only [lift,slots,mid,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  module

def residual (T : Shifts G) (h k : ℝ) (a : ℕ → Phase G) (z : ℕ → G → Jet) (j : ℕ) :=
  z (j+1) - z j - increment T h k (a j)

theorem defect_sum (steps : ∀ i < N, x (i+1)-x i = k • a i)
    (z : ℕ → G → Jet) {i : ℕ} (hi : i ≤ N) :
    z i - lift T h (x i) = z 0 - lift T h (x 0) +
      ∑ j ∈ Finset.range i, residual T h k a z j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih (Nat.le_of_succ_le hi),
      residual,← lift_sub (steps i hi)]
    abel

def Stored (T : Shifts G) (h k : ℝ) (a : ℕ → Phase G) (N : ℕ) (z : ℕ → G → Jet) :=
  ∀ i < N, z (i+1) - z i = increment T h k (a i)

theorem defect_preserved (steps : ∀ i < N, x (i+1)-x i = k • a i)
    {z : ℕ → G → Jet} (stored : Stored T h k a N z) {i : ℕ} (hi : i ≤ N) :
    z i - lift T h (x i) = z 0 - lift T h (x 0) := by
  rw [defect_sum steps z hi]
  have zero : ∑ j ∈ Finset.range i, residual T h k a z j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [residual,stored j ((Finset.mem_range.mp hj).trans_le hi),sub_self]
  rw [zero,add_zero]

structure Transported (T : Shifts G) (h : ℝ) (x : ℕ → Phase G)
    (N : ℕ) (z : ℕ → G → Jet) : Prop where
  exact : ∀ i ≤ N, z i = lift T h (x i)
  node : ∀ i ≤ N, Reconstructed T h (x i) (z i)
  midpoint : ∀ i < N, Reconstructed T h (mid (x (i+1)) (x i)) (mid (z (i+1)) (z i))
  cell : ∀ i < N, ∀ θ : ℝ,
    Reconstructed T h (affine θ (x i) (x (i+1))) ((1-θ) • z i + θ • z (i+1))

theorem transport (hc : ForwardCommutes T) (hh : h ≠ 0)
    (steps : ∀ i < N, x (i+1)-x i = k • a i)
    {z : ℕ → G → Jet} (stored : Stored T h k a N z) (start : z 0 = lift T h (x 0)) :
    Transported T h x N z := by
  have eq (i : ℕ) (hi : i ≤ N) : z i = lift T h (x i) :=
    sub_eq_zero.mp ((defect_preserved steps stored hi).trans (sub_eq_zero.mpr start))
  refine ⟨eq,?_,?_,?_⟩
  · intro i hi
    rw [eq i hi]
    exact reconstructed hc hh _
  · intro i hi
    rw [eq i hi.le,eq _ hi,← lift_mid]
    exact reconstructed hc hh _
  · intro i hi θ
    rw [eq i hi.le,eq _ hi,← lift_affine]
    exact reconstructed hc hh _

def Branch (T : Shifts G) (h κ e μ k : ℝ) (N : ℕ) (x : ℕ → Phase G) : Prop :=
  ∃ a : ℕ → Phase G,
    (∀ i < N, x (i+1)-x i = k • a i ∧
      Canonical (H T h κ e μ) omega (mid (x (i+1)) (x i)) (a i)) ∧
    Stored T h k a N (lift T h ∘ x) ∧ Transported T h x N (lift T h ∘ x) ∧
    ∀ z, Stored T h k a N z →
      (∀ i ≤ N, z i - lift T h (x i) = z 0 - lift T h (x 0)) ∧
      (z 0 = lift T h (x 0) → Transported T h x N z)

theorem branch (hc : ForwardCommutes T) (hh : h ≠ 0)
    (updates : ∀ i < N, Update T h κ e μ k (x i) (x (i+1))) :
    Branch T h κ e μ k N x := by
  have aux (i : ℕ) : ∃ v, i < N → x (i+1)-x i = k • v ∧
      Canonical (H T h κ e μ) omega (mid (x (i+1)) (x i)) v := by
    by_cases hi : i < N
    · obtain ⟨v,hv⟩ := updates i hi
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose a law using aux
  have steps (i) (hi : i < N) := (law i hi).1
  have stored : Stored T h k a N (lift T h ∘ x) := fun i hi => lift_sub (steps i hi)
  exact ⟨a,law,stored,transport hc hh steps stored rfl,fun _ hz =>
    ⟨fun _ hi => defect_preserved steps hz hi,transport hc hh steps hz⟩⟩

#print axioms lift_sub
#print axioms defect_sum
#print axioms defect_preserved
#print axioms transport
#print axioms branch
end Lattice
end EMKG.Full.PositiveStep
