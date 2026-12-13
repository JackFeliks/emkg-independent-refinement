import ChooseFinal
import ActualSmooth

/-! A branch criterion using only the two actual states and the mesh.
The reference trajectory, constants and compact region appear only in
the proof. The test is for exact algebraic roots. -/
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


def Accept (κ e μ T : ℝ) (n N : ℕ) (x y : Phase (Grid n)) : Prop :=
  Update (moves n) (spacing n) κ e μ (T/N) x y ∧
  Selector.jump (moves n) (spacing n) x y ≤ budget n (T/N)

def Accepted (κ e μ T : ℝ) (n N : ℕ) (seed : Seed) (m : ℕ) (x : ℕ → Phase (Grid n)) : Prop :=
  x 0 = seed n ∧ ∀ i < m, Accept κ e μ T n N (x i) (x (i+1))

def freePath (κ e μ T : ℝ) (seed : Seed) : Family :=
  fun p => evolve (Selector.free (moves p.1) (spacing p.1) κ e μ (T/p.2)) (seed p.1)

theorem Track.local_test {x : ℕ → Phase (Grid n)}
    (tr : Track U κ e μ T b f C L D n N x seed) (he : e ≠ 0)
    (P : AllPolicies U κ e μ T b f C L D n N seed) :
    Accepted κ e μ T n N seed N x ∧
    ∀ i < N, ∀ z, Selector.jump (moves n) (spacing n) (x i) z ≤ budget n (T/N) →
      Inside (moves n) (spacing n) U z := by
  obtain ⟨v,cov,close⟩ := P.common he
  have a := close x ⟨tr.ini,tr.update,tr.inside⟩
  have d (i : ℕ) (hi : i < N) := cov i hi _ _ (a i hi.le) (a _ hi)
  exact ⟨⟨tr.ini,fun i hi => ⟨tr.update i hi,(d i hi).1⟩⟩,fun i hi => (d i hi).2⟩

theorem Accepted.inside {m : ℕ} {x : ℕ → Phase (Grid n)} (a : Accepted κ e μ T n N seed m x)
    (hm : m ≤ N) (he : e ≠ 0) (P : AllPolicies U κ e μ T b f C L D n N seed) :
    ∀ i ≤ m, Inside (moves n) (spacing n) U (x i) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      have q := (P.least he).1
      rw [a.1,← q.ini]
      exact q.inside _ (Nat.zero_le _)
    | succ j =>
      have hj : j < N := lt_of_lt_of_le hi hm
      obtain ⟨y,tr,eq⟩ := P.extend he hj.le x a.1
        (fun i h => (a.2 i (by omega)).1) (fun i h => ih i (by omega) (by omega))
      have bd := (a.2 j hi).2
      rw [eq j le_rfl] at bd
      exact (tr.local_test he P).2 j hj _ bd

theorem Accepted.complete {m : ℕ} {x : ℕ → Phase (Grid n)} (a : Accepted κ e μ T n N seed m x)
    (hm : m ≤ N) (he : e ≠ 0) (P : AllPolicies U κ e μ T b f C L D n N seed) :
    ∃ y, Track U κ e μ T b f C L D n N y seed ∧ Accepted κ e μ T n N seed N y ∧
      ∀ i ≤ m, x i = y i := by
  obtain ⟨y,tr,eq⟩ := P.extend he hm x a.1 (fun i h => (a.2 i h).1) (a.inside hm he P)
  exact ⟨y,tr,(tr.local_test he P).1,eq⟩

theorem Accepted.best {m : ℕ} {x : ℕ → Phase (Grid n)} (a : Accepted κ e μ T n N seed m x)
    (hm : m < N) (he : e ≠ 0) (P : AllPolicies U κ e μ T b f C L D n N seed) :
    let z := Selector.free (moves n) (spacing n) κ e μ (T/N) m (x m)
    Selector.Best (moves n) (spacing n) κ e μ (T/N) (x m) z ∧
      Accept κ e μ T n N (x m) z := by
  obtain ⟨y,tr,ay,eq⟩ := a.complete hm.le he P
  have h := (tr.local_test he P).2 m hm
  have hj := (ay.2 m hm).2
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  have pick := (Selector.free_spec _ _ _ _ _ _ _ m _ (y (m+1)) hh.ne' he
    (tr.inside m hm.le) (tr.inside _ hm) (tr.update m hm) (fun z hz => h z (hz.trans hj))).1
  rw [eq m le_rfl]
  exact ⟨pick,pick.1,(pick.2 _ (tr.update m hm)).trans hj⟩

theorem AllPolicies.free_run (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0) :
    let x := freePath κ e μ T seed (n,N)
    Accepted κ e μ T n N seed N x ∧
    ∀ i < N, Selector.Best (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1)) := by
  let x := freePath κ e μ T seed (n,N)
  have a (m : ℕ) (hm : m ≤ N) : Accepted κ e μ T n N seed m x := by
    induction m with
    | zero => exact ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      have ac := ih (Nat.le_of_succ_le hm)
      refine ⟨ac.1,?_⟩
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · exact (ac.best hm he P).2
      · exact ac.2 i lt
  exact ⟨a N le_rfl,fun i hi => ((a i hi.le).best hi he P).1⟩

#print axioms Track.local_test
#print axioms Accepted.inside
#print axioms Accepted.complete
#print axioms Accepted.best
#print axioms AllPolicies.free_run
end EMKG.Full.Geometry.Charged.Jets.Cauchy
