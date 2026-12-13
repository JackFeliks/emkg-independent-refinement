import ActualBranch
import ActualMinimum
import GravityData

/-! Identification of every node of a bounded trajectory with the genuine
Picard update. Spatial resolution is fixed before the time cutoff. -/

noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep PreQ Metric
open Repair.Midpoint (mid)
open Repair.Midpoint.Gauge (Shifts)
open scoped NNReal ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]

structure Agreement (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (N : ℕ) (x : ℕ → Phase G) (r M : ℝ) : Prop where
  selected : ∀ i < N, Selected T h κ e μ k (x i) r M
  next : ∀ i < N, x (i+1) = pick T h κ e μ k (x i)
  unique : ∀ i < N, ∀ y, Inside T h U y → Update T h κ e μ k (x i) y → y = x (i+1)
  nearest : ∀ i < N, ∀ y, y = x (i+1) ↔ Update T h κ e μ k (x i) y ∧
    ∀ z, Update T h κ e μ k (x i) z → ‖y-x i‖ ≤ ‖z-x i‖
  residual : ∀ i < N, ∀ y, ‖y-x i‖ ≤ r →
    ‖y-x (i+1)‖ ≤ 2*‖Step.residual (rhs T h κ e μ) k (x i) y‖
  iterate : ∀ i < N, ∀ m : ℕ, ‖(Step.iterate (rhs T h κ e μ) k (x i))^[m] (x i) - x (i+1)‖ ≤
    (1/2:ℝ)^m * (|k| * M)
  graph : ∀ i < N, 0 ≤ k →
    ∀ y : ℝ → Phase G, ContinuousOn y (Icc 0 k) →
      (∀ j ∈ Icc 0 k, Update T h κ e μ j (x i) (y j)) → y k = x (i+1)
  policy : ∀ p : ℕ → Phase G → Phase G, Legal T h U κ e μ k p →
    ∀ i < N, p i (x i) = x (i+1)
  same : ∀ y : ℕ → Phase G, y 0 = x 0 → (∀ i ≤ N, Inside T h U (y i)) →
    (∀ i < N, Update T h κ e μ k (y i) (y (i+1))) → ∀ i ≤ N, y i = x i

/-- Agreement needs only genuine updates in one region. No reference error,
numerical smoothness, or bound on the time derivative is assumed. -/
theorem agreement (T : Shifts G) (h : ℝ) (U : Region) (κ e μ : ℝ)
    (hh : h ≠ 0) (he : e ≠ 0) :
    ∃ r δ M : ℝ, 0 < r ∧ 0 < δ ∧ 0 < M ∧ ∀ k : ℝ, |k| ≤ δ →
      ∀ (N : ℕ) (x : ℕ → Phase G), (∀ i ≤ N, Inside T h U (x i)) →
        (∀ i < N, Update T h κ e μ k (x i) (x (i+1))) → Agreement T h U κ e μ k N x r M := by
  obtain ⟨r,δ,M,hr,hd,hm,sel⟩ := inside T h κ e μ U hh he
  refine ⟨r,δ,M,hr,hd,hm,?_⟩
  intro k hk N x hx step
  have act (i : ℕ) (hi : i < N) := sel (x i) (hx i hi.le) k hk
  have nxt (i : ℕ) (hi : i < N) : x (i+1) = pick T h κ e μ k (x i) :=
    (act i hi).2 _ (hx _ hi) (step i hi)
  have uniq (i : ℕ) (hi : i < N) (y : Phase G) (hy : Inside T h U y)
      (upd : Update T h κ e μ k (x i) y) : y = x (i+1) :=
    ((act i hi).2 y hy upd).trans (nxt i hi).symm
  refine ⟨fun i hi => (act i hi).1,nxt,uniq,?_,?_,?_,?_,?_,?_⟩
  · intro i hi y
    rw [nxt i hi]
    exact (act i hi).1.nearest y
  · intro i hi y hy
    rw [nxt i hi]
    exact (act i hi).1.residual y hy
  · intro i hi m
    rw [nxt i hi]
    exact (act i hi).1.rate m
  · intro i hi pos y cy u
    have H (j : ℝ) (hj : j ∈ Icc 0 k) : Selected T h κ e μ j (x i) r M := by
      have small : |j| ≤ δ := by
        rw [abs_of_nonneg hj.1]
        exact hj.2.trans ((le_abs_self k).trans hk)
      exact (sel _ (hx i hi.le) _ small).1
    exact (no_jump hr H y cy u k ⟨pos,le_rfl⟩).trans (nxt i hi).symm
  · intro p L i hi
    obtain ⟨insideP,stepP⟩ := L i _ (hx i hi.le) ⟨_,hx _ hi,step i hi⟩
    exact uniq i hi _ insideP stepP
  · intro y ini bounded upd i hi
    induction i with
    | zero => exact ini
    | succ i ih =>
      apply uniq i hi _ (bounded _ hi)
      rw [← ih (Nat.le_of_succ_le hi)]
      exact upd i hi

/-- Reconstruct every time node from the initial state by repeated
application of the Picard limit, without any further root choices. -/
theorem Agreement.reconstruct {T : Shifts G} {h : ℝ} {U : Region}
    {κ e μ k r M : ℝ} {N : ℕ} {x : ℕ → Phase G}
    (a : Agreement T h U κ e μ k N x r M) :
    ∀ i ≤ N, x i = (pick T h κ e μ k)^[i] (x 0) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', a.next i hi, ih (Nat.le_of_succ_le hi)]

#print axioms Agreement.reconstruct
#print axioms agreement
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

theorem track_agreement (U : Region) (κ e μ T : ℝ) (he : e ≠ 0) (n : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {b f : Fields} {C L D : ℝ} {x : ℕ → Phase (Grid n)} {seed : Seed},
        Track U κ e μ T b f C L D n N x seed →
        Selector.Agreement (moves n) (spacing n) U κ e μ (T/N) N x r M := by
  obtain ⟨r,δ,M,hr,hd,hm,all⟩ := Selector.agreement (moves n) (spacing n) U κ e μ (Algebra.dh n).ne' he
  have lim : Tendsto (fun N : ℕ => |T/(N:ℝ)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_const_div_atTop_nhds_zero_nat T).abs
  refine ⟨r,M,hr,hm,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds hd)] with N hN
  intro b f C L D x seed tr
  exact all (T/N) (le_of_lt hN) N x tr.inside tr.update

/-- Existence and all five families of test bounds use the same physical
tracks. The additional exact root identity holds eventually in the time
index at each sufficiently fine spatial index. -/
theorem GravityJoint.selected {κ e μ T : ℝ} {b f : Fields} {seed : Seed}
    (H : GravityJoint κ e μ T b f seed) (he : e ≠ 0) :
    ∃ (U : Region) (C L D : ℝ), GravityTests U κ e μ T b f C L D ∧
      ∀ᶠ n : ℕ in atTop, ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop,
        0 < N ∧ ∃ x, Track U κ e μ T b f C L D n N x seed ∧
          Selector.Agreement (moves n) (spacing n) U κ e μ (T/N) N x r M := by
  obtain ⟨U,C,L,D,_,_,_,_,_,_,⟨n₀,N₀,hN₀,run⟩,tests⟩ := H
  refine ⟨U,C,L,D,tests,?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨r,M,hr,hm,sel⟩ := track_agreement U κ e μ T he n
  refine ⟨r,M,hr,hm,?_⟩
  filter_upwards [eventually_ge_atTop N₀,sel] with N hN a
  obtain ⟨x,hx⟩ := run n hn N hN
  exact ⟨lt_of_lt_of_le hN₀ hN,x,hx,a hx⟩

#print axioms track_agreement
#print axioms GravityJoint.selected
end EMKG.Full.Geometry.Charged.Jets.Cauchy
