import EdgeStep
import SymBase

/-! Spatial derivative convergence relative to the same time-discrete
comparison. The observed slope includes the first differences of all
the differentiated slots of the Hamiltonian jet. -/
noncomputable section
namespace EMKG.Full.Selector
open PositiveStep Relative Geometry.Charged.Jets.Cauchy
open Repair.ProductWords (axis)
open scoped Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def jetSlope (n : ℕ) (x : Phase (Grid n)) (i : Axis) (j : Grid n) : Jet :=
  (spacing n)⁻¹ • (J (moves n) (spacing n) (moves n i j) x - J (moves n) (spacing n) j x)

def SlopeControl (n : ℕ) (R : ℝ) (x v : Phase (Grid n)) : Prop :=
  ∀ i, Real.sqrt ((∑ j, ‖jetSlope n x i j - jetSlope n v i j‖^2) /
      (Fintype.card (Grid n) : ℝ)) ≤ R*(spacing n)^2 ∧
    ∀ j, ‖jetSlope n x i j - jetSlope n v i j‖ ≤
      Real.sqrt (R^2*(2*π)^3) * Real.sqrt (spacing n)

theorem slope_control {n : ℕ} {R : ℝ} {x v : Phase (Grid n)}
    (h : ∀ i, observedRms (moves n) (spacing n)
      (translate (axis (n+1) i) (x-v) - (x-v)) ≤ R*(spacing n)^3) :
    SlopeControl n R x v := by
  intro i
  have hh : 0 < spacing n := Repair.ProductWords.step_pos _
  let w := (spacing n)⁻¹ • (translate (axis (n+1) i) (x-v) - (x-v))
  have norm (j : Grid n) : jetSlope n x i j - jetSlope n v i j = J (moves n) (spacing n) j w := by
    unfold jetSlope w
    rw [map_smul,map_sub,translate_J,add_comm (axis (n+1) i) j,map_sub,map_sub,← smul_sub]
    change (spacing n)⁻¹ • (_ - _) = (spacing n)⁻¹ •
      ((J (moves n) (spacing n) (moves n i j) x - J (moves n) (spacing n) (moves n i j) v) -
        (J (moves n) (spacing n) j x - J (moves n) (spacing n) j v))
    rw [sub_sub_sub_comm]
  have bd : observedRms (moves n) (spacing n) w ≤ R*(spacing n)^2 :=
    (observed_scale (h i) (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)
  simp only [norm]
  refine ⟨bd,fun j => ?_⟩
  refine (observed_point (C := R/2) (bd.trans_eq (by ring)) j).trans_eq ?_
  unfold pointDiameter
  rw [show 2*(R/2) = R by ring,Real.sqrt_mul (by positivity)]

#print axioms slope_control
end EMKG.Full.Selector
