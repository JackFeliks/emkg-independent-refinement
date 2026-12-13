import AxisPath

/-! Transfer through the explicit acceptance criterion. The physical chart
used to construct the symmetric witness need not coincide with the chart
in the joint limit. The admissibility test uses neither chart. -/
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
variable {B : ℝ} {a : Fin 3}

theorem ExactRun.prefix {x : ℕ → Phase (Grid n)} (r : ExactRun U κ e μ T B a n N (seed n) x)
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

theorem ExactRun.transfer {V : Region} {x y : ℕ → Phase (Grid n)}
    (r : ExactRun V κ e μ T B a n N (seed n) x)
    (tr : Track U κ e μ T b f C L D n N y seed)
    (ac : Accepted κ e μ T n N seed N y)
    (det : (∀ i < N, StepBounds (moves n) (spacing n) κ B (T/N) (y i) (y (i+1))) →
      Determined (moves n) (spacing n) U κ e μ (T/N) N y) :
    ExactRun U κ e μ T B a n N (seed n) y := by
  have eq := (r.prefix le_rfl y).mp ac
  have bd (i : ℕ) (hi : i < N) : StepBounds (moves n) (spacing n) κ B (T/N) (y i) (y (i+1)) := by
    rw [eq i hi.le,eq _ hi]
    exact r.steps i hi
  refine ⟨tr.ini,tr.inside,?_,bd,det bd,?_⟩
  · intro i hi
    rw [eq _ hi]
    exact r.symmetric i hi
  · intro i hi z
    rw [eq _ hi.le,eq _ hi]
    exact r.only i hi z

structure ExactMesh (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D B : ℝ)
    (a : Fin 3) (n N : ℕ) (seed : Seed) : Prop where
  mesh : SelectedMesh U κ e μ T b f C L D n N seed
  free : ExactRun U κ e μ T B a n N (seed n) (freePath κ e μ T seed (n,N))
  all : ∀ x, InRegion U κ e μ T n N seed x ∨ Accepted κ e μ T n N seed N x →
    ExactRun U κ e μ T B a n N (seed n) x ∧ Track U κ e μ T b f C L D n N x seed
  prefixes : ∀ m ≤ N, ∀ y, Accepted κ e μ T n N seed m y ↔
    ∀ i ≤ m, y i = freePath κ e μ T seed (n,N) i

def ExactJoint (κ e μ T : ℝ) (b f : Fields) (seed : Seed) (a : Fin 3) : Prop :=
  ∃ (U : Region) (C L D B : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧ 0 ≤ B ∧
    (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
    Tendsto (jointError T C) Refinement (𝓝 0) ∧
    Tendsto (gaussError e T C L) Refinement (𝓝 0) ∧
    Tendsto (physicalError T C D) Refinement (𝓝 0) ∧
    (∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, ExactMesh U κ e μ T b f C L D B a n N seed) ∧
    GravityTests U κ e μ T b f C L D ∧
    EveryTest κ e μ T (freePath κ e μ T seed) ∧
    ∀ X : Family, (∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (X p)) →
      Follows U κ e μ T b f C L D X seed ∧ EveryTest κ e μ T X

theorem axis_limit {s : ℕ} (ord : 4 ≤ s) (hk : κ ≠ 0) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (near : Family.NearFlat s T f)
    (A : ℝ) (hA : 0 ≤ A)
    (good : ∀ᶠ n in atTop, (∀ j, rawGauss e (seed n) j = 0) ∧
      primaryMomentum (seed n) = 0 ∧
      observedRms (moves n) (spacing n) (seed n - samplePhase f n 0) ≤ A * spacing n^2)
    (sym : ∀ᶠ n in atTop, AxisInvariant a (seed n)) :
    BranchLimit κ e μ T b f seed ∧ SelectedLimit κ e μ T b f seed ∧
    ExactJoint κ e μ T b f seed a := by
  have bl := (choice_joint ord hk he S near A hA good).limit he S
  refine ⟨bl,bl.select hk he S.pos,?_⟩
  have law := (variational_iff κ e μ f S.regular S.periodic T).mp S.law
  obtain ⟨V,hpV,hqV,_,E⟩ :=
    edge_choice_solution_rate s κ e μ T hk he ord f S.regular S.periodic law near A hA
  obtain ⟨B,hB,r,d,exist⟩ := axis_path hk he S.pos hpV hqV E
  obtain ⟨U,C,L,D,hC,hL,hD,hp,hq,l,g,z,_,⟨c,j,run⟩,tests,_,all,_⟩ := bl
  obtain ⟨m,ready⟩ := eventually_atTop.1 (good.and sym)
  obtain ⟨i,k,det⟩ := one_sided_track U κ e μ T B hk he S.pos hB hp hq
  let n₀ := max (max r m) (max i c)
  let N₀ := max d (max k j)
  have fine (n : ℕ) (hn : n₀ ≤ n) (N : ℕ) (hN : N₀ ≤ N) :
      ExactMesh U κ e μ T b f C L D B a n N seed := by
    obtain ⟨⟨hr,hm⟩,hi,hc⟩ := (show (r ≤ n ∧ m ≤ n) ∧ i ≤ n ∧ c ≤ n by
      simpa only [n₀,max_le_iff] using hn)
    obtain ⟨hd,hk',hj⟩ := (show d ≤ N ∧ k ≤ N ∧ j ≤ N by simpa only [N₀,max_le_iff] using hN)
    have mesh := run n hc N hj
    obtain ⟨init,axis⟩ := ready n hm
    obtain ⟨x,rx⟩ := exist n hr N hd a (seed n) axis init.2.2
    have apply_run (y : ℕ → Phase (Grid n)) (hy : InRegion U κ e μ T n N seed y) :
        ExactRun U κ e μ T B a n N (seed n) y ∧ Track U κ e μ T b f C L D n N y seed := by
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

#print axioms ExactRun.prefix
#print axioms ExactRun.transfer
#print axioms axis_limit
end EMKG.Full.Geometry.Charged.Jets.Cauchy
