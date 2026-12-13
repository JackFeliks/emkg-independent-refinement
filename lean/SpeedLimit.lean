import SpeedPicard

/-! Independent space-time convergence persists on the full product filter.
The additional restriction on the time-to-space ratio is only for uniqueness. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open PositiveStep

theorem cfl_paths (U : Region) (κ e μ : ℝ) (he : e ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ)
      (N : ℕ) (x : ℕ → Phase I), 0 < h → h ≤ 1 → |k| ≤ c*h →
      (∀ i ≤ N, Inside T h U (x i)) → (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) →
      Determined T h U κ e μ k N x := by
  obtain ⟨c,hc,uniq⟩ := cfl_unique U κ e μ he
  refine ⟨c,hc,?_⟩
  intro I _ T h k N x hh sh sk hx upd
  have next (i : ℕ) (hi : i < N) (y : Phase I) (hy : Inside T h U y)
      (step : Update T h κ e μ k (x i) y) : y = x (i+1) :=
    uniq T h k _ _ _ hh sh sk (inside_mid T h U _ _ (hx i hi.le) (hx _ hi))
      (inside_mid T h U _ _ (hx i hi.le) hy) (upd i hi) step
  refine ⟨next,?_,?_⟩
  · intro p law i hi
    obtain ⟨insideP,stepP⟩ := law i _ (hx i hi.le) ⟨_,hx _ hi,upd i hi⟩
    exact next i hi _ insideP stepP
  · intro y ini bounded step i hi
    induction i with
    | zero => exact ini
    | succ i ih =>
      apply next i hi _ (bounded _ hi)
      rw [← ih (Nat.le_of_succ_le hi)]
      exact step i hi

#print axioms cfl_paths
end EMKG.Full.Selector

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



def CFLJoint (κ e μ T : ℝ) (b f : Fields) (seed : Seed) : Prop :=
  ∃ (U : Region) (C L D c : ℝ), 0 < c ∧ 0 ≤ C ∧ 0 ≤ L ∧ 0 ≤ D ∧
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
    (∀ᶠ p in Refinement, |T/(p.2:ℝ)| ≤ c*spacing p.1 → ∀ x,
      InRegion U κ e μ T p.1 p.2 seed x →
      Selector.Determined (moves p.1) (spacing p.1) U κ e μ (T/p.2) p.2 x) ∧
    ∀ᶠ p in Refinement, |T/(p.2:ℝ)| ≤ c*spacing p.1 → ∀ x,
      Accepted κ e μ T p.1 p.2 seed p.2 x →
      Selector.Determined (moves p.1) (spacing p.1) U κ e μ (T/p.2) p.2 x ∧
      ∀ i < p.2, Selector.PicardRate (moves p.1) (spacing p.1) κ e μ (T/p.2) (x i) (x (i+1))

theorem BranchLimit.cfl (H : BranchLimit κ e μ T b f seed) (he : e ≠ 0) (ht : 0 < T) :
    CFLJoint κ e μ T b f seed := by
  obtain ⟨U,C,L,D,hC,hL,hD,hp,hq,l,g,q,o,⟨a,d,run⟩,tests,best,all,_⟩ := H
  obtain ⟨c₁,h₁,det⟩ := Selector.cfl_paths U κ e μ he
  obtain ⟨c₂,h₂,iter⟩ := Selector.cfl_picard U κ e μ he
  let c := min c₁ c₂
  have hc : 0 < c := lt_min h₁ h₂
  obtain ⟨n₀,N₀,cuts⟩ := grid_cutoffs ht zero_lt_one zero_lt_one
  have uniq : ∀ᶠ p in Refinement, |T/(p.2:ℝ)| ≤ c*spacing p.1 → ∀ x,
      InRegion U κ e μ T p.1 p.2 seed x →
      Selector.Determined (moves p.1) (spacing p.1) U κ e μ (T/p.2) p.2 x := by
    unfold Refinement
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop n₀),
      tendsto_snd.eventually (eventually_ge_atTop N₀)] with p hn hN
    intro sk x hx
    exact det _ _ _ _ x (Algebra.dh p.1) (cuts _ hn _ hN).1
      (sk.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Algebra.dh p.1).le)) hx.2.2 hx.2.1
  refine ⟨U,C,L,D,c,hc,hC,hL,hD,hp,hq,l,g,q,o,⟨a,d,run⟩,tests,best,all,uniq,?_⟩
  unfold Refinement at uniq ⊢
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop a),
    tendsto_snd.eventually (eventually_ge_atTop d),uniq,
    tendsto_fst.eventually (eventually_ge_atTop n₀),
    tendsto_snd.eventually (eventually_ge_atTop N₀)] with p hn hN u hn' hN'
  intro sk x hx
  have r := run _ hn _ hN
  have inside := hx.region he r.policies
  have safe := ((r.all x inside).local_test he r.policies).2
  refine ⟨u sk x inside,?_⟩
  intro i hi
  exact iter _ _ _ _ _ (Algebra.dh p.1) (cuts _ hn' _ hN').1
    (sk.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Algebra.dh p.1).le))
    (hx.2 i hi).1 (fun z hz => safe i hi z (hz.trans (hx.2 i hi).2))

open Subsidiary

theorem cfl_from_constraints (s : ℕ) (ord : 4 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (κ e μ : ℝ), κ ≠ 0 → e ≠ 0 →
      ∀ d : Spatial → CanonicalPoint, ContDiff ℝ ∞ d → FieldPeriodic (fun z => d z.2) →
      (∀ j, (d j).1.1 ∈ admissibleConfigs) → Constrained κ e μ d → DataSmall s d δ →
      ∃ (T : ℝ) (f : Fields) (A : ℝ) (seed : Seed), 0 < T ∧
        (∀ j, fieldValue f (0,j) = d j) ∧ Corrected e (initial d) A seed ∧
        ∀ t ∈ Ioc 0 T, Joined κ e μ t (initial d) f ∧
          CFLJoint κ e μ t (initial d) f seed := by
  obtain ⟨δ,pδ,start⟩ := branch_from_constraints s ord
  refine ⟨δ,pδ,?_⟩
  intro κ e μ hk he d hd hp ha hc sm
  obtain ⟨T,f,A,seed,hT,eq,init,slabs⟩ := start κ e μ hk he d hd hp ha hc sm
  refine ⟨T,f,A,seed,hT,eq,init,?_⟩
  intro t ht
  obtain ⟨j,h⟩ := slabs t ht
  exact ⟨j,h.cfl he ht.1⟩


#print axioms BranchLimit.cfl
#print axioms cfl_from_constraints
end EMKG.Full.Geometry.Charged.Jets.Cauchy
