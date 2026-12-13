import ActualRegion
import ChoosePoint
import PrimaryAffine

/-! Compact convex domain for all displacement nodes. Strict jet clearance
at every node puts the entire history in the interior at each fixed mesh. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k : ℝ} {U : Region} {n N : ℕ}

abbrev History (n N : ℕ) := Fin (N+1) → Phase (Grid n)

def pathBody (U : Region) (N : ℕ) (u : Phase (Grid n)) : Set (History n N) :=
  {p | ∀ i, Inside (moves n) (spacing n) U (u + p i)}

theorem path_compact (U : Region) (N : ℕ) (u : Phase (Grid n)) :
    IsCompact (pathBody U N u) := by
  let S := {v | Inside (moves n) (spacing n) U v}
  have eq : pathBody U N u = (fun q : History n N => fun i => q i - u) ''
      {q | ∀ i, q i ∈ S} := by
    ext p
    constructor
    · intro h
      exact ⟨fun i => u + p i,h,funext fun i => add_sub_cancel_left _ _⟩
    · rintro ⟨q,hq,rfl⟩ i
      rw [add_sub_cancel]
      exact hq i
  rw [eq]
  exact (isCompact_pi_infinite (s:=fun _ => S) (fun _ => inside_compact _ _ _)).image
    (by fun_prop)

theorem path_convex (U : Region) (N : ℕ) (u : Phase (Grid n)) :
    Convex ℝ (pathBody U N u) := by
  intro p hp q hq a b ha hb hab i
  change Inside _ _ _ (u + (a • p i + b • q i))
  have eq : u + (a • p i + b • q i) = affine b (u + p i) (u + q i) := by
    rw [show a = 1-b by linarith]
    unfold affine
    module
  rw [eq]
  exact Geometry.Charged.Jets.Cauchy.inside_affine (hp i) (hq i) ⟨hb,by linarith⟩

theorem path_interior {u : Phase (Grid n)} {p : History n N} {ρ : ℝ} (hr : 0 < ρ)
    (buf : ∀ i, BufferAt U (moves n) (spacing n) (u + p i) ρ) :
    p ∈ interior (pathBody U N u) := by
  apply mem_interior_iff_mem_nhds.mpr
  have each (i : Fin (N+1)) (j : Grid n) : ∀ᶠ q in 𝓝 p,
      slots (base (spacing n)) (J (moves n) (spacing n)) (u + q i) j ∈ U.S := by
    let f := fun q : History n N => slots (base (spacing n)) (J (moves n) (spacing n)) (u + q i) j
    have cf : Continuous f := by unfold f slots; fun_prop
    filter_upwards [cf.continuousAt.eventually (Metric.ball_mem_nhds (f p) hr)] with q hq
    have close := Metric.mem_ball.mp hq
    rw [dist_eq_norm] at close
    exact buf i j _ close.le
  have all := eventually_all.mpr (fun i => eventually_all.mpr (each i))
  filter_upwards [all] with q hq
  exact fun i j => hq i j

#print axioms path_compact
#print axioms path_convex
#print axioms path_interior
end EMKG.Full.Selector
