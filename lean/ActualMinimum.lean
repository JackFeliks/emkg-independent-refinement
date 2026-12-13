import ActualInside
import ActualPolicy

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

/-- The state increments may be large. Compactness uses only a prescribed
physical region and smoothness of the true Hamiltonian on its midpoints. -/
theorem root_compact (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (hh : h ≠ 0) (he : e ≠ 0) (x : Phase G) (hx : Inside T h U x) :
    IsCompact {y : Phase G | Inside T h U y ∧ Update T h κ e μ k x y} := by
  let S := {y : Phase G | Inside T h U y}
  have c : IsCompact S := inside_compact T h U
  have sm (y : Phase G) (hy : y ∈ S) :
      ContDiffAt ℝ 2 (Full.H T h κ e μ) (mid y x) :=
    grid_smooth hh he κ μ (fun i => U.hs _ (inside_mid T h U x y hx hy i))
  have cf : ContinuousOn (fun y => rhs T h κ e μ (mid y x)) S := by
    intro y hy
    have d : ContDiffAt ℝ 1 (rhs T h κ e μ) (mid y x) := by
      change ContDiffAt ℝ 1 ((raiseOmega (G:=G)) ∘ fderiv ℝ (Full.H T h κ e μ)) (mid y x)
      exact (raiseOmega (G:=G)).contDiff.contDiffAt.comp _
        ((sm _ hy).fderiv_right (m:=1) (by norm_num))
    have cm : ContinuousAt (fun z => mid z x) y := by unfold mid; fun_prop
    exact (d.continuousAt.tendsto.comp cm.tendsto).mono_left nhdsWithin_le_nhds
  have cl := c.isClosed.isClosed_eq
    (show ContinuousOn (fun y => y-x) S from continuousOn_id.sub continuousOn_const)
    (show ContinuousOn (fun y => k • rhs T h κ e μ (mid y x)) S from continuousOn_const.smul cf)
  have eq : {y : Phase G | Inside T h U y ∧ Update T h κ e μ k x y} =
      {y ∈ S | y-x = k • rhs T h κ e μ (mid y x)} := by
    ext y
    constructor
    · rintro ⟨hy,v,hv,can⟩
      have vel : v = rhs T h κ e μ (mid y x) :=
        velocity_grid ((sm y hy).differentiableAt (by norm_num)) can
      exact ⟨hy,by rw [hv,vel]⟩
    · rintro ⟨hy,hv⟩
      exact ⟨hy,_,hv,canonical_grid ((sm y hy).differentiableAt (by norm_num))⟩
  rw [eq]
  exact c.of_isClosed_subset cl (fun _ hy => hy.1)

def Minimizes (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (x y : Phase G) : Prop :=
  Inside T h U y ∧ Update T h κ e μ k x y ∧
  ∀ z, Inside T h U z → Update T h κ e μ k x z → ‖y-x‖ ≤ ‖z-x‖

/-- Tie breaking uses classical choice. Outside the feasible domain, the
default value does not claim that a stationary update solves the equation. -/
def minimum (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (_i : ℕ) (x : Phase G) : Phase G := by
  classical
  exact if p : ∃ y, Minimizes T h U κ e μ k x y then p.choose else x

theorem minimum_spec (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (hh : h ≠ 0) (he : e ≠ 0) (x : Phase G) (hx : Inside T h U x)
    (ex : ∃ y, Inside T h U y ∧ Update T h κ e μ k x y) :
    Inside T h U (minimum T h U κ e μ k 0 x) ∧
    Update T h κ e μ k x (minimum T h U κ e μ k 0 x) ∧
    ∀ y, Inside T h U y → Update T h κ e μ k x y →
      ‖minimum T h U κ e μ k 0 x - x‖ ≤ ‖y-x‖ := by
  classical
  have comp := root_compact T h U κ e μ k hh he x hx
  obtain ⟨z,hz,best⟩ := comp.exists_isMinOn ex
    (f:=fun y => ‖y-x‖) ((continuous_id.sub continuous_const).norm.continuousOn)
  have H : ∃ y, Minimizes T h U κ e μ k x y :=
    ⟨z,hz.1,hz.2,fun w hw step => isMinOn_iff.mp best w ⟨hw,step⟩⟩
  change Minimizes T h U κ e μ k x (minimum T h U κ e μ k 0 x)
  rw [minimum,dif_pos H]
  exact H.choose_spec

theorem minimum_legal (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (hh : h ≠ 0) (he : e ≠ 0) : Legal T h U κ e μ k (minimum T h U κ e μ k) := by
  intro i x hx ex
  have s := minimum_spec T h U κ e μ k hh he x hx ex
  exact ⟨s.1,s.2.1⟩

/-- Accept a proposed root exactly when it is admissible and satisfies
the unmodified update. Otherwise use the least-displacement policy. -/
def prefer (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (q : ℕ → Phase G → Phase G) (i : ℕ) (x : Phase G) : Phase G := by
  classical
  exact if Inside T h U (q i x) ∧ Update T h κ e μ k x (q i x)
    then q i x else minimum T h U κ e μ k i x

theorem prefer_legal (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (q : ℕ → Phase G → Phase G) (hh : h ≠ 0) (he : e ≠ 0) :
    Legal T h U κ e μ k (prefer T h U κ e μ k q) := by
  intro i x hx ex
  classical
  unfold prefer
  split
  · assumption
  · exact minimum_legal T h U κ e μ k hh he i x hx ex

theorem prefer_eq (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ)
    (q : ℕ → Phase G → Phase G) (i : ℕ) (x : Phase G)
    (inU : Inside T h U (q i x)) (upd : Update T h κ e μ k x (q i x)) :
    prefer T h U κ e μ k q i x = q i x := by
  classical
  rw [prefer,if_pos (And.intro inU upd)]

#print axioms root_compact
#print axioms minimum_spec
#print axioms minimum_legal
#print axioms prefer_legal
#print axioms prefer_eq
end EMKG.Full.Selector
