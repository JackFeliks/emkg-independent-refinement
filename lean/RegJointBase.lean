import ChooseLimit

/-! Chart transfer for a regular history with no translation hypothesis.
The accepted endpoint rule is independent of the region in which the
regular history was produced, as in AxisLimit. We recover the uniform
step estimate and uniqueness for every accepted prefix. -/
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

open Selector
variable {B : ℝ}

structure RegularRun (U : Region) (κ e μ T B : ℝ)
    (n N : ℕ) (u : Phase (Grid n)) (x : ℕ → Phase (Grid n)) : Prop where
  start : x 0 = u
  inside : ∀ i ≤ N, Inside (moves n) (spacing n) U (x i)
  steps : ∀ i < N, StepBounds (moves n) (spacing n) κ B (T/N) (x i) (x (i+1))
  determined : Determined (moves n) (spacing n) U κ e μ (T/N) N x
  only : ∀ i < N, ∀ z, Accept κ e μ T n N (x i) z ↔ z = x (i+1)

theorem RegularRun.prefix {x : ℕ → Phase (Grid n)} (r : RegularRun U κ e μ T B n N (seed n) x)
    {m : ℕ} (hm : m ≤ N) (y : ℕ → Phase (Grid n)) :
    Accepted κ e μ T n N seed m y ↔ ∀ i ≤ m, y i = x i := by
  constructor
  · intro ac i hi
    induction i with
    | zero => exact ac.1.trans r.start.symm
    | succ i ih =>
      have s := ac.2 i hi
      rw [ih (Nat.le_of_succ_le hi)] at s
      exact (r.only i (hi.trans hm) _).mp s
  · intro eq
    refine ⟨(eq 0 (Nat.zero_le _)).trans r.start,?_⟩
    intro i hi
    rw [eq i hi.le]
    exact (r.only i (hi.trans_le hm) _).mpr (eq _ hi)

theorem RegularRun.transfer {V : Region} {x y : ℕ → Phase (Grid n)}
    (r : RegularRun V κ e μ T B n N (seed n) x)
    (tr : Track U κ e μ T b f C L D n N y seed)
    (ac : Accepted κ e μ T n N seed N y)
    (det : (∀ i < N, StepBounds (moves n) (spacing n) κ B (T/N) (y i) (y (i+1))) →
      Determined (moves n) (spacing n) U κ e μ (T/N) N y) :
    RegularRun U κ e μ T B n N (seed n) y := by
  have eq := (r.prefix le_rfl y).mp ac
  have bd (i : ℕ) (hi : i < N) : StepBounds (moves n) (spacing n) κ B (T/N) (y i) (y (i+1)) := by
    rw [eq i hi.le,eq _ hi]
    exact r.steps i hi
  refine ⟨tr.ini,tr.inside,bd,det bd,?_⟩
  · intro i hi z
    rw [eq _ hi.le,eq _ hi]
    exact r.only i hi z

structure RegularMesh (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D B : ℝ)
      (n N : ℕ) (seed : Seed) : Prop where
  mesh : SelectedMesh U κ e μ T b f C L D n N seed
  free : RegularRun U κ e μ T B n N (seed n) (freePath κ e μ T seed (n,N))
  all : ∀ x, InRegion U κ e μ T n N seed x ∨ Accepted κ e μ T n N seed N x →
    RegularRun U κ e μ T B n N (seed n) x ∧ Track U κ e μ T b f C L D n N x seed
  prefixes : ∀ m ≤ N, ∀ y, Accepted κ e μ T n N seed m y ↔
    ∀ i ≤ m, y i = freePath κ e μ T seed (n,N) i

def RegularJoint (κ e μ T : ℝ) (b f : Fields) (seed : Seed) : Prop :=
  ∃ (U : Region) (C L D B : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧ 0 ≤ B ∧
    (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
    Tendsto (jointError T C) Refinement (𝓝 0) ∧
    Tendsto (gaussError e T C L) Refinement (𝓝 0) ∧
    Tendsto (physicalError T C D) Refinement (𝓝 0) ∧
    (∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, RegularMesh U κ e μ T b f C L D B n N seed) ∧
    GravityTests U κ e μ T b f C L D ∧
    EveryTest κ e μ T (freePath κ e μ T seed) ∧
    ∀ X : Family, (∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (X p)) →
      Follows U κ e μ T b f C L D X seed ∧ EveryTest κ e μ T X


theorem RegularJoint.of_runs {V : Region} (hk : κ ≠ 0) (he : e ≠ 0) (hT : 0 < T)
    (bl : BranchLimit κ e μ T b f seed)
    (good : ∃ B : ℝ, 0 ≤ B ∧ ∃ r d : ℕ, ∀ n ≥ r, ∀ N ≥ d,
      ∃ x, RegularRun V κ e μ T B n N (seed n) x) :
    RegularJoint κ e μ T b f seed := by
  obtain ⟨B,hB,r,d,exist⟩ := good
  obtain ⟨U,C,L,D,hC,hL,hD,hp,hq,l,g,z,_,⟨c,j,run⟩,tests,_,all,_⟩ := bl
  obtain ⟨i,k,det⟩ := one_sided_track U κ e μ T B hk he hT hB hp hq
  let n₀ := max r (max i c)
  let N₀ := max d (max k j)
  have fine (n : ℕ) (hn : n₀ ≤ n) (N : ℕ) (hN : N₀ ≤ N) :
      RegularMesh U κ e μ T b f C L D B n N seed := by
    obtain ⟨hr,hi,hc⟩ := (show r ≤ n ∧ i ≤ n ∧ c ≤ n by
      simpa only [n₀,max_le_iff] using hn)
    obtain ⟨hd,hk',hj⟩ := (show d ≤ N ∧ k ≤ N ∧ j ≤ N by simpa only [N₀,max_le_iff] using hN)
    have mesh := run n hc N hj
    obtain ⟨x,rx⟩ := exist n hr N hd
    have apply_run (y : ℕ → Phase (Grid n)) (hy : InRegion U κ e μ T n N seed y) :
        RegularRun U κ e μ T B n N (seed n) y ∧ Track U κ e μ T b f C L D n N y seed := by
      have tr := mesh.all y hy
      exact ⟨rx.transfer tr (tr.local_test he mesh.policies).1 (det n hi N hk' tr),tr⟩
    have rf := (apply_run _ ((mesh.policies.free_run he).1.region he mesh.policies)).1
    refine ⟨mesh,rf,fun y h => apply_run y (h.elim id fun ac => ac.region he mesh.policies),
      fun _ hm => rf.prefix hm⟩
  have valid (X : Family) (ac : ∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (X p)) :
      Follows U κ e μ T b f C L D X seed ∧ EveryTest κ e μ T X := by
    apply all
    unfold Refinement at *
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n₀),
      tendsto_snd.eventually (eventually_ge_atTop N₀),ac] with p hn hN act
    exact act.region he (fine _ hn _ hN).mesh.policies
  refine ⟨U,C,L,D,B,hC,hL,hD,hB,hp,hq,l,g,z,⟨n₀,N₀,fine⟩,tests,(valid _ ?_).2,valid⟩
  unfold Refinement
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n₀),
    tendsto_snd.eventually (eventually_ge_atTop N₀)] with p hn hN
  exact ((fine _ hn _ hN).mesh.policies.free_run he).1


/-- Uniformity for every reached prefix, including the last step. -/
theorem RegularJoint.uniform (r : RegularJoint κ e μ T b f seed) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m ≤ N, ∀ x,
      Accepted κ e μ T n N seed m x → ∀ i < m,
        StepBounds (moves n) (spacing n) κ B (T/N) (x i) (x (i+1)) := by
  obtain ⟨_,_,_,_,B,_,_,_,hB,_,_,_,_,_,⟨n₀,N₀,all⟩,_⟩ := r
  refine ⟨B,hB,n₀,N₀,?_⟩
  intro n hn N hN m hm x accepted i hi
  have mesh := all n hn N hN
  have eq := (mesh.prefixes m hm x).mp accepted
  rw [eq _ hi.le, eq _ hi]
  exact mesh.free.steps i (hi.trans_le hm)

/-- Every accepted prefix shorter than the evolution admits exactly one
accepted next endpoint. The competitor has no derivative hypothesis. -/
theorem RegularJoint.unique (r : RegularJoint κ e μ T b f seed) :
    ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ∀ m < N, ∀ x,
      Accepted κ e μ T n N seed m x → ∃! y, Accept κ e μ T n N (x m) y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨n₀,N₀,all⟩,_⟩ := r
  refine ⟨n₀,N₀,?_⟩
  intro n hn N hN m hm x accepted
  have mesh := all n hn N hN
  rw [(mesh.prefixes m hm.le x).mp accepted m le_rfl]
  exact ⟨_,(mesh.free.only m hm _).mpr rfl,fun y => (mesh.free.only m hm y).mp⟩

#print axioms RegularRun.prefix
#print axioms RegularRun.transfer
#print axioms RegularJoint.of_runs
#print axioms RegularJoint.uniform
#print axioms RegularJoint.unique
end EMKG.Full.Geometry.Charged.Jets.Cauchy
