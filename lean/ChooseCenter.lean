import ChooseExample
import ChooseLimit

/-! The same fixed datum underlies multiple algebraic roots and the
verified evolution. No Gauss projection is needed for this datum. -/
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

open Subsidiary Gowdy

abbrev centerSeed : Seed := fun n => ExactTest.lattice n 0 0

theorem center_limit :
    Constrained 3 1 (1/2) centerData ∧
    (∀ z, normalMatterEnergy 1 (1/2) (initial centerData) z = 1/2) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = centerData j) ∧
      (∀ n, samplePhase f n 0 = centerSeed n) ∧
      ∀ t ∈ Ioc 0 T, Joined 3 1 (1/2) t (initial centerData) f ∧
        BranchLimit 3 1 (1/2) t (initial centerData) f centerSeed ∧
        SelectedLimit 3 1 (1/2) t (initial centerData) f centerSeed := by
  obtain ⟨a,b,T,f,ht,eq,sam,go⟩ := choice_center
  refine ⟨a,b,T,f,ht,eq,sam,?_⟩
  intro t h
  obtain ⟨j,P⟩ := go t h
  have r := P.limit one_ne_zero j.actual
  exact ⟨j,r,r.select (by norm_num) one_ne_zero h.1⟩

theorem BranchLimit.first (H : BranchLimit κ e μ T b f seed)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) (B : ℝ) (hB : 0 ≤ B) :
    ∃ a d : ℕ, ∀ n ≥ a, ∀ N ≥ d, ∀ y z : Phase (Grid n),
      Accept κ e μ T n N (seed n) y → Accept κ e μ T n N (seed n) z →
      Selector.StepBounds (moves n) (spacing n) κ B (T/N) (seed n) z → y = z := by
  obtain ⟨U,_,_,_,_,_,_,hp,hq,_,_,_,_,⟨a,d,run⟩,_⟩ := H
  obtain ⟨η,δ,hη,hδ,eq⟩ := Selector.one_sided_unique U κ e μ B hk he hB hp hq
  obtain ⟨i,j,cut⟩ := grid_cutoffs ht hη hδ
  refine ⟨max a i,max d j,?_⟩
  intro n hn N hN y z hy hz bounds
  obtain ⟨ha,hi⟩ := max_le_iff.mp hn
  obtain ⟨hd,hj⟩ := max_le_iff.mp hN
  obtain ⟨sh,pos,pk,sk,_⟩ := cut n hi N hj
  have P := (run n ha N hd).policies
  have tr := (P.least he).1
  have guard := (tr.local_test he P).2 0 pos
  have start := tr.inside 0 pos.le
  rw [tr.ini] at guard start
  have hh := dh n
  exact eq _ _ _ _ _ _ ((abs_of_pos hh).le.trans sh) hh.ne' pk.le sk (moves_commute n)
    start (guard y hy.2) (guard z hz.2) hy.1 hz.1 bounds

#print axioms center_limit
#print axioms BranchLimit.first
end EMKG.Full.Geometry.Charged.Jets.Cauchy
