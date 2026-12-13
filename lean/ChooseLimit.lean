import ChooseFree

/-! No unknown region, solution, regularity constant or future iterate occurs
in Accept, Accepted or freePath. All paths refer to the unmodified Update. -/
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


structure LocalSelection (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ)
    (n N : ℕ) (seed : Seed) : Prop where
  positive : 0 < N
  free : let x := freePath κ e μ T seed (n,N)
         Accepted κ e μ T n N seed N x ∧ Track U κ e μ T b f C L D n N x seed ∧
         ∀ i < N, Selector.Best (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1))
  advance : ∀ m < N, ∀ x, Accepted κ e μ T n N seed m x →
    ∃ z, Accept κ e μ T n N (x m) z ∧ Selector.Best (moves n) (spacing n) κ e μ (T/N) (x m) z
  extend : ∀ m ≤ N, ∀ x, Accepted κ e μ T n N seed m x →
    ∃ y, Accepted κ e μ T n N seed N y ∧
      Track U κ e μ T b f C L D n N y seed ∧ ∀ i ≤ m, x i = y i
  exact : ∀ x, Accepted κ e μ T n N seed N x ↔ Track U κ e μ T b f C L D n N x seed
  diameter : ∀ x y, Accepted κ e μ T n N seed N x → Accepted κ e μ T n N seed N y →
    Spread n N C x y ∧ PointSpread n N C x y

theorem Accepted.region {x : ℕ → Phase (Grid n)}
    (a : Accepted κ e μ T n N seed N x) (he : e ≠ 0)
    (P : AllPolicies U κ e μ T b f C L D n N seed) : InRegion U κ e μ T n N seed x :=
  ⟨a.1,fun i hi => (a.2 i hi).1,a.inside le_rfl he P⟩

theorem SelectedMesh.local_selection (r : SelectedMesh U κ e μ T b f C L D n N seed)
    (he : e ≠ 0) : LocalSelection U κ e μ T b f C L D n N seed := by
  have P := r.policies
  obtain ⟨ac,opt⟩ := P.free_run he
  refine ⟨r.positive,⟨ac,r.all _ (ac.region he P),opt⟩,?_,?_,?_,?_⟩
  · intro m hm x a
    have d := a.best hm he P
    exact ⟨_,d.2,d.1⟩
  · intro m hm x a
    obtain ⟨y,tr,ay,eq⟩ := a.complete hm he P
    exact ⟨y,ay,tr,eq⟩
  · exact fun x => ⟨fun a => r.all x (a.region he P),fun tr => (tr.local_test he P).1⟩
  · exact fun x y hx hy => r.diameter x y (hx.region he P) (hy.region he P)

def SelectedLimit (κ e μ T : ℝ) (b f : Fields) (seed : Seed) : Prop :=
  ∃ (U : Region) (C L D : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
    (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
    Tendsto (jointError T C) Refinement (𝓝 0) ∧
    Tendsto (gaussError e T C L) Refinement (𝓝 0) ∧
    Tendsto (physicalError T C D) Refinement (𝓝 0) ∧
    Tendsto (pointDiameter C) atTop (𝓝 0) ∧
    (∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, LocalSelection U κ e μ T b f C L D n N seed) ∧
    GravityTests U κ e μ T b f C L D ∧
    EveryTest κ e μ T (freePath κ e μ T seed) ∧
    (∀ X : Family, (∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (X p)) →
      Follows U κ e μ T b f C L D X seed ∧ EveryTest κ e μ T X) ∧
    (∀ᶠ n : ℕ in atTop, ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      Selector.Agreement (moves n) (spacing n) U κ e μ (T/N) N
        (freePath κ e μ T seed (n,N)) r M) ∧
    ∀ B : ℝ, 0 ≤ B → ∀ᶠ p in Refinement, ∀ x,
      Accepted κ e μ T p.1 p.2 seed p.2 x →
      (∀ i < p.2, Selector.StepBounds (moves p.1) (spacing p.1) κ B (T/p.2) (x i) (x (i+1))) →
      Selector.Determined (moves p.1) (spacing p.1) U κ e μ (T/p.2) p.2 x

theorem BranchLimit.select (H : BranchLimit κ e μ T b f seed)
    (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T) : SelectedLimit κ e μ T b f seed := by
  obtain ⟨U,C,L,D,hC,hL,hD,hp,hq,l,g,q,o,⟨a,d,run⟩,tests,_,all,_⟩ := H
  have sol (n : ℕ) (hn : a ≤ n) (N : ℕ) (hN : d ≤ N) := (run n hn N hN).local_selection he
  have fine : ∀ᶠ p in Refinement, LocalSelection U κ e μ T b f C L D p.1 p.2 seed := by
    unfold Refinement
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop a),
      tendsto_snd.eventually (eventually_ge_atTop d)] with p hn hN
    exact sol _ hn _ hN
  have valid (X : Family) (ac : ∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (X p)) :
      Follows U κ e μ T b f C L D X seed ∧ EveryTest κ e μ T X := by
    apply all
    filter_upwards [fine,ac] with p r a
    have tr := (r.exact _).mp a
    exact ⟨tr.ini,tr.update,tr.inside⟩
  have ac : ∀ᶠ p in Refinement, Accepted κ e μ T p.1 p.2 seed p.2 (freePath κ e μ T seed p) :=
    fine.mono (fun _ r => r.free.1)
  refine ⟨U,C,L,D,hC,hL,hD,hp,hq,l,g,q,o,⟨a,d,sol⟩,tests,(valid _ ac).2,valid,?_,?_⟩
  · filter_upwards [eventually_ge_atTop a] with n hn
    obtain ⟨r,M,hr,hm,sel⟩ := track_agreement U κ e μ T he n
    refine ⟨r,M,hr,hm,?_⟩
    filter_upwards [eventually_ge_atTop d,sel] with N hN act
    exact act (sol n hn N hN).free.2.1
  · intro B hB
    obtain ⟨n₀,N₀,det⟩ := one_sided_track U κ e μ T B hk he ht hB hp hq
    unfold Refinement
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n₀),
      tendsto_snd.eventually (eventually_ge_atTop N₀),fine] with p hn hN r
    intro x h
    exact det _ hn _ hN ((r.exact x).mp h)

open Subsidiary

theorem select_from_constraints (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          SelectedLimit κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := branch_from_constraints s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨T,f,A,seed,hT,eq,init,slabs⟩ := start κ e μ hk he d hd hp ha hc sm
  refine ⟨T,f,A,seed,hT,eq,init,?_⟩
  intro t ht
  obtain ⟨j,h⟩ := slabs t ht
  exact ⟨j,h.select hk he ht.1⟩

theorem select_magnetic :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧
        SelectedLimit 1 2 1 t magneticData f (initialGrid 2 magneticData) := by
  obtain ⟨init,T,f,hT,eq,slabs⟩ := branch_magnetic
  refine ⟨init,T,f,hT,eq,?_⟩
  intro t ht
  obtain ⟨m,h⟩ := slabs t ht
  exact ⟨m,h.select one_ne_zero (by norm_num) ht.1⟩

#print axioms SelectedMesh.local_selection
#print axioms BranchLimit.select
#print axioms select_from_constraints
#print axioms select_magnetic
end EMKG.Full.Geometry.Charged.Jets.Cauchy
