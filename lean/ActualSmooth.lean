import ActualPolicy
import RootControl
import HamiltonianSplit
import GravityData

/-! Independent mesh cutoffs for uniqueness relative to a regular exact
trajectory. The competing update has no speed or second difference bound.
Regularity of the first trajectory remains a hypothesis. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Repair.JetVariation
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {G : Type} [Fintype G]

/-- Same-input residual estimate with the numerical side uncapped.
The cutoffs do not depend on the grid, the step or the endpoints. -/
theorem one_sided_estimate (U : Region) (κ e μ L : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hL : 0 ≤ L)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η δ Z : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ Z ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k M : ℝ) (x y v : Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U v →
      Update T h κ e μ k x y → Compare T h κ e μ L k M x v →
      defectSq T h (y-v) ≤ Z*k*M := by
  obtain ⟨η,c,B,K,W,D,hη,hc,_,hD,eqv,cost⟩ :=
    uncapped U κ e μ L hκ he hp ht (Length.hamiltonian_split U κ e μ he L hL)
  refine ⟨η,c/(2*(1+D)),2*D/c,hη,by positivity,by positivity,?_⟩
  intro I _ T h k M x y v sh hh hk sk comm hx hy hv upd cmp
  have small : k*D ≤ c/2 := by
    have bound := (le_div_iff₀ (show 0 < 2*(1+D) by positivity)).mp sk
    linarith only [hk, bound]
  have growth := cost T h k M x y x v sh hh hk comm hx hy hx hv upd cmp
  have lower := (eqv T h y v sh hy hv).1
  have upper := (eqv T h x x sh hx hx).2
  have hz : defectSq T h (x-x) = 0 := (defectSq_eq_zero_iff T h _).mpr (sub_self x)
  rw [hz] at growth upper
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  linarith only [growth,lower,upper,mul_le_mul_of_nonneg_right small (obs_nonneg T h (y-v))]

/-- Two checks on the visible endpoints alone. These require additional
spatial regularity at the midpoint and an observed increment of order k. -/
def StepBounds (T : Shifts G) (h κ L k : ℝ) (x v : Phase G) : Prop :=
  ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => mid v x) 0) L ∧
  ∀ i, ‖J T h i (v-x)‖ ≤ k * L

theorem one_sided_unique (U : Region) (κ e μ L : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hL : 0 ≤ L)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ) (x y v : Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      Inside T h U x → Inside T h U y → Inside T h U v →
      Update T h κ e μ k x y → Update T h κ e μ k x v →
      StepBounds T h κ L k x v → y = v := by
  obtain ⟨η,δ,Z,hη,hδ,_,est⟩ := one_sided_estimate U κ e μ L hκ he hL hp ht
  refine ⟨η,δ,hη,hδ,?_⟩
  intro I _ T h k x y v sh hh hk sk comm hx hy hv upd cmp bd
  obtain ⟨b,dv,hb⟩ := cmp
  rcases hk.eq_or_lt with rfl | pos
  · obtain ⟨a,dy,_⟩ := upd
    rw [zero_smul] at dy dv
    exact (sub_eq_zero.mp dy).trans (sub_eq_zero.mp dv).symm
  have speed (i : I) : ‖J T h i b‖ ≤ L := by
    have s := bd.2 i
    rw [dv,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos pos] at s
    exact le_of_mul_le_mul_left s pos
  have zero := est T h k 0 x y v sh hh pos.le sk comm hx hy hv upd
    ⟨b,b,dv,hb,bd.1,speed,((defectSq_eq_zero_iff T h _).mpr (sub_self b)).le⟩
  rw [mul_zero] at zero
  exact sub_eq_zero.mp ((defectSq_eq_zero_iff T h _).mp (le_antisymm zero (obs_nonneg T h _)))

structure Determined (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (N : ℕ) (x : ℕ → Phase G) : Prop where
  unique : ∀ i < N, ∀ y, Inside T h U y → Update T h κ e μ k (x i) y → y = x (i+1)
  policy : ∀ p : ℕ → Phase G → Phase G, Legal T h U κ e μ k p →
    ∀ i < N, p i (x i) = x (i+1)
  same : ∀ y : ℕ → Phase G, y 0 = x 0 → (∀ i ≤ N, Inside T h U (y i)) →
    (∀ i < N, Update T h κ e μ k (y i) (y (i+1))) → ∀ i ≤ N, y i = x i

/-- Only one path needs the extra regularity. Neither the trajectory
length nor the number of spatial sites enters the cutoffs. -/
theorem one_sided_paths (U : Region) (κ e μ L : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hL : 0 ≤ L)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧
    ∀ {I : Type} [Fintype I] (T : Shifts I) (h k : ℝ) (N : ℕ) (x : ℕ → Phase I),
      |h| ≤ η → h ≠ 0 → 0 ≤ k → k ≤ δ → Commuting T →
      (∀ i ≤ N, Inside T h U (x i)) → (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) →
      (∀ i < N, StepBounds T h κ L k (x i) (x (i+1))) → Determined T h U κ e μ k N x := by
  obtain ⟨η,δ,hη,hδ,uniq⟩ := one_sided_unique U κ e μ L hκ he hL hp ht
  refine ⟨η,δ,hη,hδ,?_⟩
  intro I _ T h k N x sh hh hk sk comm hx upd bd
  have next (i : ℕ) (hi : i < N) (y : Phase I) (hy : Inside T h U y)
      (step : Update T h κ e μ k (x i) y) : y = x (i+1) :=
    uniq T h k _ _ _ sh hh hk sk comm (hx i hi.le) hy (hx _ hi) step (upd i hi) (bd i hi)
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

#print axioms one_sided_estimate
#print axioms one_sided_unique
#print axioms one_sided_paths
end EMKG.Full.Selector

namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open Set Filter PositiveStep
open scoped ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 24576
open Physical ADM ADM.Bridge SmoothLimit ConstraintContact
open EMKG.Uniform EMKG.Uniform.Series EMKG.Uniform.Torus

/-- Independent spatial and temporal cutoffs for an exact regular track.
All other admissible trajectories from that seed agree at every time node. -/
theorem one_sided_track (U : Region) (κ e μ T L : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hT : 0 < T) (hL : 0 ≤ L)
    (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ n₀ N₀ : ℕ, ∀ n ≥ n₀, ∀ N ≥ N₀,
      ∀ {b f : Fields} {C A D : ℝ} {x : ℕ → Phase (Grid n)} {seed : Seed},
        Track U κ e μ T b f C A D n N x seed →
        (∀ i < N, Selector.StepBounds (moves n) (spacing n) κ L (T/N) (x i) (x (i+1))) →
        Selector.Determined (moves n) (spacing n) U κ e μ (T/N) N x := by
  obtain ⟨η,δ,hη,hδ,all⟩ := Selector.one_sided_paths U κ e μ L hκ he hL hp ht
  obtain ⟨n₀,N₀,cuts⟩ := grid_cutoffs hT hη hδ
  refine ⟨n₀,N₀,?_⟩
  intro n hn N hN b f C A D x seed tr bd
  obtain ⟨sh,_,hk,sk,_⟩ := cuts n hn N hN
  have hh := Algebra.dh n
  exact all (moves n) (spacing n) (T/N) N x ((abs_of_pos hh).le.trans sh) hh.ne'
    hk.le sk (moves_commute n) tr.inside tr.update bd

#print axioms one_sided_track
end EMKG.Full.Geometry.Charged.Jets.Cauchy
