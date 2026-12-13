import ChooseData
import ActualAgreement

/-! No lookahead. Any exact finite prefix in the one region has a completion.
The region and the cutoffs are fixed before one specifies that prefix. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus
variable {κ e μ T : ℝ} {b f : Fields}
open Algebra
variable {U : Region} {C L D : ℝ} {n N : ℕ} {seed : Seed}


def leastPath (U : Region) (κ e μ T : ℝ) (seed : Seed) : Family :=
  fun p => evolve (Selector.minimum (moves p.1) (spacing p.1) U κ e μ (T/p.2)) (seed p.1)

theorem AllPolicies.least (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0) :
    let x := leastPath U κ e μ T seed (n,N)
    Track U κ e μ T b f C L D n N x seed ∧
    ∀ i < N, Selector.Minimizes (moves n) (spacing n) U κ e μ (T/N) (x i) (x (i+1)) := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have tr := P.run _ (Selector.minimum_legal _ _ _ _ _ _ _ hh.ne' he)
  refine ⟨tr, fun i hi => ?_⟩
  exact Selector.minimum_spec _ _ _ _ _ _ _ hh.ne' he _ (tr.inside i hi.le)
    ⟨_,tr.inside (i+1) hi,tr.update i hi⟩

theorem AllPolicies.extend (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0)
    {m : ℕ} (_hm : m ≤ N) (x : ℕ → Phase (Grid n)) (ini : x 0 = seed n)
    (upd : ∀ i < m, Update (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1)))
    (ins : ∀ i ≤ m, Inside (moves n) (spacing n) U (x i)) :
    ∃ y, Track U κ e μ T b f C L D n N y seed ∧ ∀ i ≤ m, x i = y i := by
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  let q : Policy n := fun i _ => x (i+1)
  let p := Selector.prefer (moves n) (spacing n) U κ e μ (T/N) q
  refine ⟨evolve p (seed n), P.run _ (Selector.prefer_legal _ _ _ _ _ _ _ q hh.ne' he),?_⟩
  intro i hi
  induction i with
  | zero => exact ini
  | succ i ih =>
    rw [evolve,← ih (Nat.le_of_succ_le hi)]
    exact (Selector.prefer_eq _ _ _ _ _ _ _ q i (x i) (ins _ hi) (upd i hi)).symm

theorem AllPolicies.next (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0)
    {m : ℕ} (hm : m < N) (x : ℕ → Phase (Grid n)) (ini : x 0 = seed n)
    (upd : ∀ i < m, Update (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1)))
    (ins : ∀ i ≤ m, Inside (moves n) (spacing n) U (x i)) :
    ∃ z, Inside (moves n) (spacing n) U z ∧
      Update (moves n) (spacing n) κ e μ (T/N) (x m) z := by
  obtain ⟨y,tr,eq⟩ := P.extend he hm.le x ini upd ins
  rw [eq m le_rfl]
  exact ⟨y (m+1), tr.inside _ hm, tr.update _ hm⟩

theorem AllPolicies.any (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (pos : 0 < N)
    (x : ℕ → Phase (Grid n)) (h : InRegion U κ e μ T n N seed x) :
    Track U κ e μ T b f C L D n N x seed := by
  obtain ⟨ini,upd,ins⟩ := h
  obtain ⟨y,tr,eq⟩ := P.extend he le_rfl x ini upd ins
  have ctrl := transport_control tr.control eq
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  refine ⟨ini,upd,ins,ctrl,Lattice.branch (moves_commute n) hh.ne' upd,?_,?_,?_,
    primary_track S.pos pos S.constraints upd ctrl,?_⟩
  · intro i hi
    rw [eq i hi]
    exact tr.zero i hi
  · intro i hi
    rw [eq i hi.le, eq (i+1) hi]
    exact tr.mean i hi
  · intro t ht
    obtain ⟨i,hi,θ,hθ,et,rest⟩ := tr.time t ht
    refine ⟨i,hi,θ,hθ,et,?_⟩
    rw [eq i hi.le, eq (i+1) hi]
    exact rest
  · rw [eq 0 (Nat.zero_le _)]
    exact tr.start

#print axioms AllPolicies.least
#print axioms AllPolicies.extend
#print axioms AllPolicies.next
#print axioms AllPolicies.any
end EMKG.Full.Geometry.Charged.Jets.Cauchy
