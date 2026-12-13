import SpeedBound
import ChoosePoint
import WaveEdges
import WaveCommon

/-! Uniformity at a single step. The only spatial hypothesis concerns
the edge increment of the observed midpoint. The Hamiltonian supplies
the time difference even when the time step is arbitrarily small. -/
noncomputable section
namespace EMKG.Full.Selector
open Set Filter PositiveStep Relative
open Repair.Midpoint (mid)
open Repair.ProductWords (axis)
open scoped ContDiff Topology Real
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {κ e μ T k : ℝ} {U : Region} {n N : ℕ}

open Repair.Midpoint.Gauge (Shifts)

def EdgeRegular {I : Type} [Fintype I] (S : Shifts I) (h C : ℝ) (x : Phase I) : Prop :=
  ∀ i j, ‖J S h (S i j) x - J S h j x‖ ≤ C*h

theorem hamiltonian_step (U : Region) (κ e μ C : ℝ) (he : e ≠ 0) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {I : Type} [Fintype I] (S : Shifts I) (h k : ℝ) (x y : Phase I),
      0 < h → 0 ≤ k → Inside S h U x → Inside S h U y → Update S h κ e μ k x y →
      EdgeRegular S h C (mid y x) → StepBounds S h κ B k x y := by
  obtain ⟨L,hL,read⟩ := edge_readout U κ C hC
  obtain ⟨M,hM,vel⟩ := uniform_speed U κ e μ C he hC
  refine ⟨max L M,hL.trans (le_max_left _ _),?_⟩
  rintro I _ S h k x y hh hk hx hy ⟨a,step,can⟩ edge
  have hm := inside_mid S h U x y hx hy
  have d := read S h _ hh hm edge
  refine ⟨⟨fun i j z => (d.dw i j z).trans (le_max_left _ _),
    fun i j l z => (d.dy i j l z).trans (le_max_left _ _),
    fun i j l z => (d.dz i j l z).trans (le_max_left _ _),
    fun i j z => (d.rz i j z).trans (le_max_left _ _)⟩,?_⟩
  intro i
  rw [step,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left ((vel S h _ a hh hm edge can i).trans (le_max_right _ _)) hk

theorem edge_clearance {ρ D : ℝ} {x v : Phase (Grid n)}
    (small : Geometry.Charged.Jets.Cauchy.pointDiameter (D/2) n ≤ ρ/2)
    (buf : BufferAt U (moves n) (spacing n) v ρ)
    (near : observedRms (moves n) (spacing n) (x-v) ≤ D*(spacing n)^2) :
    BufferAt U (moves n) (spacing n) x (ρ/2) := by
  have bound := Geometry.Charged.Jets.Cauchy.observed_point (C:=D/2)
    (near.trans_eq (by ring))
  intro i z h
  apply buf i
  refine (norm_sub_le_norm_sub_add_norm_sub z _ _).trans ((add_le_add h ?_).trans
    (show ρ/2+ρ/2 ≤ ρ by linarith))
  rw [slots,slots,add_sub_add_left_eq_sub,← map_sub]
  exact (bound i).trans small

#print axioms hamiltonian_step
#print axioms edge_clearance
end EMKG.Full.Selector
