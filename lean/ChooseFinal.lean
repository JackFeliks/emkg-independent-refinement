import ChooseDiameter
import ChoosePoint

/-! Exact selection, no stalls, independent refinements and the shrinking
diameter of the whole in-region solution set. -/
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


def PointClose (n : ℕ) (C : ℝ) (w : Phase (Grid n)) : Prop :=
  ‖fun z => J (moves n) (spacing n) z w‖ ≤ pointDiameter C n ∧
  ‖site w‖ ≤ pointDiameter C n

def PointSpread (n N : ℕ) (C : ℝ) (x y : ℕ → Phase (Grid n)) : Prop :=
  (∀ i ≤ N, PointClose n C (x i - y i)) ∧ ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1,
    PointClose n C (affine θ (x i) (x (i+1)) - affine θ (y i) (y (i+1)))

def EveryTest (κ e μ T : ℝ) (X : Family) : Prop :=
  (∀ a, UniformZero T X (phys κ e μ a)) ∧
  (∀ {s : Scalar} (S : Test s), UniformZero T X (hhGen κ e μ S)) ∧
  (∀ {v : Axis → Scalar} (B : ∀ i, Test (v i)), UniformZero T X (ccGen κ e μ B)) ∧
  (∀ {v : Axis → Scalar} (B : ∀ i, Test (v i)), UniformZero T X (ddGen κ e μ B)) ∧
  ∀ {s : Scalar}, Test s → UniformZero T X (ggGen e s)

structure SelectedMesh (U : Region) (κ e μ T : ℝ) (b f : Fields) (C L D : ℝ)
    (n N : ℕ) (seed : Seed) : Prop where
  positive : 0 < N
  policies : AllPolicies U κ e μ T b f C L D n N seed
  least : let x := leastPath U κ e μ T seed (n,N)
          Track U κ e μ T b f C L D n N x seed ∧
          ∀ i < N, Selector.Minimizes (moves n) (spacing n) U κ e μ (T/N) (x i) (x (i+1))
  complete : ∀ m ≤ N, ∀ x : ℕ → Phase (Grid n), x 0 = seed n →
    (∀ i < m, Update (moves n) (spacing n) κ e μ (T/N) (x i) (x (i+1))) →
    (∀ i ≤ m, Inside (moves n) (spacing n) U (x i)) →
    ∃ y, Track U κ e μ T b f C L D n N y seed ∧ ∀ i ≤ m, x i = y i
  all : ∀ x, InRegion U κ e μ T n N seed x → Track U κ e μ T b f C L D n N x seed
  diameter : ∀ x y, InRegion U κ e μ T n N seed x → InRegion U κ e μ T n N seed y →
    Spread n N C x y ∧ PointSpread n N C x y

theorem AllPolicies.mesh (P : AllPolicies U κ e μ T b f C L D n N seed) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) (pos : 0 < N) : SelectedMesh U κ e μ T b f C L D n N seed := by
  refine ⟨pos,P,P.least he,fun _ hm => P.extend he hm,P.any he S pos,?_⟩
  intro x y hx hy
  have r := P.diameter he hx hy
  exact ⟨r,fun i hi => observed_uniform (r.1 i hi),
    fun i hi θ hθ => observed_uniform (r.2 i hi θ hθ)⟩

def BranchLimit (κ e μ T : ℝ) (b f : Fields) (seed : Seed) : Prop :=
  ∃ (U : Region) (C L D : ℝ), 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
    (∀ X ∈ U.chart, (Physical.q X).PosDef) ∧ (∀ X ∈ U.chart, Timelike X) ∧
    Tendsto (jointError T C) Refinement (𝓝 0) ∧
    Tendsto (gaussError e T C L) Refinement (𝓝 0) ∧
    Tendsto (physicalError T C D) Refinement (𝓝 0) ∧
    Tendsto (pointDiameter C) atTop (𝓝 0) ∧
    (∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀, SelectedMesh U κ e μ T b f C L D n N seed) ∧
    GravityTests U κ e μ T b f C L D ∧
    EveryTest κ e μ T (leastPath U κ e μ T seed) ∧
    (∀ X : Family, (∀ᶠ p in Refinement, InRegion U κ e μ T p.1 p.2 seed (X p)) →
      Follows U κ e μ T b f C L D X seed ∧ EveryTest κ e μ T X) ∧
    ∀ᶠ n : ℕ in atTop, ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      Selector.Agreement (moves n) (spacing n) U κ e μ (T/N) N
        (leastPath U κ e μ T seed (n,N)) r M

theorem ChoiceJoint.limit (H : ChoiceJoint κ e μ T b f seed) (he : e ≠ 0)
    (S : Spacetime κ e μ T b f) : BranchLimit κ e μ T b f seed := by
  obtain ⟨U,C,L,D,hC,hL,hD,hpU,htU,l,g,q,⟨a,d,hd,run⟩,tests⟩ := H
  have mesh (n : ℕ) (hn : a ≤ n) (N : ℕ) (hN : d ≤ N) :=
    (run n hn N hN).mesh he S (hd.trans_le hN)
  have fine : ∀ᶠ p in Refinement, SelectedMesh U κ e μ T b f C L D p.1 p.2 seed := by
    unfold Refinement
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop a),
      tendsto_snd.eventually (eventually_ge_atTop d)] with p hn hN
    exact mesh _ hn _ hN
  have every (X : Family) (Y : Follows U κ e μ T b f C L D X seed) : EveryTest κ e μ T X :=
    ⟨fun a => (tests.full a).uniform Y,fun A => (tests.scalar A).uniform Y,
      fun B => (tests.vector B).uniform Y,fun B => (tests.spatial B).uniform Y,
      fun A => (tests.gauge A).uniform Y⟩
  refine ⟨U,C,L,D,hC,hL,hD,hpU,htU,l,g,q,pointDiameter_zero C,⟨a,d,mesh⟩,tests,every _ ?_,?_,?_⟩
  · filter_upwards [fine] with p r
    exact ⟨r.positive,r.least.1⟩
  · intro X good
    have y : Follows U κ e μ T b f C L D X seed := by
      filter_upwards [fine,good] with p r hx
      exact ⟨r.positive,r.all (X p) hx⟩
    exact ⟨y,every X y⟩
  · filter_upwards [eventually_ge_atTop a] with n hn
    obtain ⟨r,M,hr,hm,sel⟩ := track_agreement U κ e μ T he n
    refine ⟨r,M,hr,hm,?_⟩
    filter_upwards [eventually_ge_atTop d,sel] with N hN act
    exact act (mesh n hn N hN).least.1

open Subsidiary

theorem branch_from_constraints (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          BranchLimit κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := choice_from_constraints s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨T,f,A,seed,hT,eq,init,slabs⟩ := start κ e μ hk he d hd hp ha hc sm
  refine ⟨T,f,A,seed,hT,eq,init,?_⟩
  intro t ht
  obtain ⟨j,h⟩ := slabs t ht
  exact ⟨j,h.limit he j.actual⟩

theorem branch_magnetic :
    Constrained 1 2 1 (magneticSlice magneticExample 1 2 1) ∧
    ∃ (T : ℝ) (f : Fields), 0 < T ∧
      (∀ j, fieldValue f (0,j) = magneticSlice magneticExample 1 2 1 j) ∧
      ∀ t ∈ Ioc 0 T, MagneticSlab t f ∧
        BranchLimit 1 2 1 t magneticData f (initialGrid 2 magneticData) := by
  obtain ⟨init,T,f,hT,eq,slabs⟩ := choice_magnetic
  refine ⟨init,T,f,hT,eq,?_⟩
  intro t ht
  obtain ⟨m,h⟩ := slabs t ht
  exact ⟨m,h.limit (by norm_num) m.joined.actual⟩

#print axioms AllPolicies.mesh
#print axioms ChoiceJoint.limit
#print axioms branch_from_constraints
#print axioms branch_magnetic

end EMKG.Full.Geometry.Charged.Jets.Cauchy
