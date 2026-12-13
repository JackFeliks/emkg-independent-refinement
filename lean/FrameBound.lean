import FrameResidual
import FramePotentialLink

/-! A common observed error and Gauss mean control each fixed
smearing even at intermediate points of a numerical time step. -/
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
open PreQ Metric ConstraintContact Cauchy

variable {κ e μ τ : ℝ} {f g : Fields} {s : Scalar} {b : Axis → Scalar}

def Measured (U : Region) (e τ : ℝ) (f : Fields) (F : Observable) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 τ, ∀ y : Phase (Grid n),
    Inside (moves n) (spacing n) U y →
    |spacing n^3 * F n t y| ≤ A * (spacing n^2 +
      PositiveStep.observedRms (moves n) (spacing n) (y - samplePhase f n t) + gaussMean e y)

private theorem mean_nonnegative {n : ℕ} (e : ℝ) (y : Phase (Grid n)) : 0 ≤ gaussMean e y :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem Controlled.measured {U : Region} {F : Observable} (h : Controlled U τ f F) (e : ℝ) :
    Measured U e τ f F := by
  obtain ⟨A,hA,x⟩ := h
  refine ⟨A,hA,?_⟩
  filter_upwards [x] with n q t ht y hy
  exact (q t ht y hy).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mean_nonnegative e y)) hA)

theorem measured_phys (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (a : Smear) :
    Measured U e τ f (phys κ e μ a) :=
  (controlled_phys hk he U S a).measured e

theorem measured_hh (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (test : Test s) :
    Measured U e τ f (hhGen κ e μ test) :=
  (controlled_hh hk he U S test).measured e

theorem measured_cc (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (test : ∀ i, Test (b i)) :
    Measured U e τ f (ccGen κ e μ test) :=
  (controlled_cc hk he U S test).measured e

theorem measured_dd (hk : κ ≠ 0) (he : e ≠ 0) (U : Region)
    (S : SmoothLimit.Spacetime κ e μ τ g f) (test : ∀ i, Test (b i)) :
    Measured U e τ f (ddGen κ e μ test) := by
  obtain ⟨A,hA,c⟩ := controlled_cc hk he U S test
  obtain ⟨B,hB,d⟩ := frame_dd_gap κ e μ test U τ
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [c] with n q t ht y hy
  have E := d n t ht y hy
  rw [mul_sub] at E
  have triangle (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_zero] using abs_sub_le x y 0
  refine ((triangle _ _).trans (add_le_add E (q t ht y hy))).trans ?_
  have h : 0 ≤ spacing n^2 + PositiveStep.observedRms (moves n) (spacing n)
      (y - samplePhase f n t) := add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  nlinarith only [mul_nonneg hA (mean_nonnegative e y),mul_nonneg hB h]

theorem measured_gg (U : Region) (_S : SmoothLimit.Spacetime κ e μ τ g f) (test : Test s) :
    Measured U e τ f (ggGen e s) := by
  obtain ⟨A,hA,x⟩ := frame_gg e test τ
  refine ⟨A,hA,Eventually.of_forall fun n t ht y _ => ?_⟩
  exact (x n t ht y).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))) hA)

#print axioms Controlled.measured
#print axioms measured_phys
#print axioms measured_hh
#print axioms measured_cc
#print axioms measured_dd
#print axioms measured_gg
end EMKG.Full.Algebra
