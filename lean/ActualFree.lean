import ActualMinimum

/-! A choice rule using only the actual update and the observed increment.
A physical comparison endpoint certifies existence of a global minimizer
when its sublevel set stays inside the regular region. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep
open Repair.Midpoint.Gauge (Shifts)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G]

def jump (T : Shifts G) (h : ℝ) (x y : Phase G) : ℝ :=
  ‖fun i => J T h i (y-x)‖

def Best (T : Shifts G) (h κ e μ k : ℝ) (x y : Phase G) : Prop :=
  Update T h κ e μ k x y ∧
  ∀ z, Update T h κ e μ k x z → jump T h x y ≤ jump T h x z

/-- The policy has no region parameter. Ties use classical choice.
If there is no minimizer the fallback is unconstrained. -/
def free (T : Shifts G) (h κ e μ k : ℝ) (_i : ℕ) (x : Phase G) : Phase G := by
  classical
  exact if p : ∃ y, Best T h κ e μ k x y then p.choose else x

theorem jump_continuous (T : Shifts G) (h : ℝ) (x : Phase G) :
    Continuous (jump T h x) := by
  unfold jump
  exact (continuous_pi (fun i => (J T h i).continuous.comp
    (continuous_id.sub continuous_const))).norm

/-- Compactness is needed only for roots in U. Any competitor outside U
has a strictly larger observed jump than the given endpoint. -/
theorem best_exists (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ) (x y : Phase G)
    (hh : h ≠ 0) (he : e ≠ 0) (hx : Inside T h U x) (hy : Inside T h U y)
    (upd : Update T h κ e μ k x y)
    (guard : ∀ z, jump T h x z ≤ jump T h x y → Inside T h U z) :
    ∃ z, Best T h κ e μ k x z := by
  have comp := root_compact T h U κ e μ k hh he x hx
  obtain ⟨z,hz,small⟩ := comp.exists_isMinOn ⟨y,hy,upd⟩ (jump_continuous T h x).continuousOn
  refine ⟨z,hz.2,?_⟩
  intro w step
  rcases le_total (jump T h x w) (jump T h x y) with le | ge
  · exact isMinOn_iff.mp small w ⟨guard w le,step⟩
  · exact (isMinOn_iff.mp small y ⟨hy,upd⟩).trans ge

theorem free_spec (T : Shifts G) (h : ℝ) (U : Region) (κ e μ k : ℝ) (i : ℕ)
    (x y : Phase G) (hh : h ≠ 0) (he : e ≠ 0) (hx : Inside T h U x) (hy : Inside T h U y)
    (upd : Update T h κ e μ k x y)
    (guard : ∀ z, jump T h x z ≤ jump T h x y → Inside T h U z) :
    Best T h κ e μ k x (free T h κ e μ k i x) ∧ Inside T h U (free T h κ e μ k i x) := by
  classical
  have ex := best_exists T h U κ e μ k x y hh he hx hy upd guard
  have pick : Best T h κ e μ k x (free T h κ e μ k i x) := by
    rw [free,dif_pos ex]
    exact ex.choose_spec
  exact ⟨pick,guard _ (pick.2 y upd)⟩

#print axioms jump_continuous
#print axioms best_exists
#print axioms free_spec
end EMKG.Full.Selector
