import BridgeMatter
import FrameMomentum
import ScalarStressSpace

/-! The four normal Einstein equations from canonical constraints.
The factor κ/2 is forced by the scalar and momentum constraint normalization. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
open Physical Set Subsidiary ConstraintContact
open scoped Matrix ContDiff Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576
variable {κ e μ T : ℝ} {f : Fields}

variable {z : SpaceTime} {t : ℝ}

theorem einstein_normal (hf : RegularFields f)
    (H : ∀ x, timeField f (t,x) = flow κ e μ f (t,x))
    (P : ∀ x, primaryZero f (t,x))
    (C : ∀ x, gravityZero κ e μ f (t,x))
    (x : Spatial) (b : Index) :
    E4 f none b (t,x) = κ/2 * stress e μ f none b (t,x) := by
  have B (j) : E4 f none (some j) (t,x) = κ/2 * stress e μ f none (some j) (t,x) := by
    have D := (C x).2 j
    rw [momC,momentum_einstein hf H P j x,← normal_momentum hf (H x) j] at D
    apply mul_left_cancel₀ (neg_ne_zero.mpr (hf.lapse (t,x)).ne')
    change -lapse f (t,x) * _ = -lapse f (t,x) * _
    unfold stress
    linear_combination D
  cases b with
  | some i => exact B i
  | none =>
    have D := (C x).1
    have J := normal_einstein hf (H x) (P x)
    dsimp only at J
    simp only [hamC,scalarConstraint,J,← normal_energy hf (H x),B,stress,
      mul_left_comm (beta f _ (t,x)) (κ/2),← Finset.mul_sum] at D
    unfold stress
    linear_combination -D/2

theorem einstein_last_column (hf : RegularFields f)
    (R : ∀ b : Index, E4 f none b z = κ/2 * stress e μ f none b z)
    (D : ∀ i j : Axis, E4 f (some i) (some j) z = κ/2 * stress e μ f (some i) (some j) z)
    (a b : Index) :
    E4 f a b z = κ/2 * stress e μ f a b z := by
  cases a with
  | none => exact R b
  | some i =>
    cases b with
    | some j => exact D i j
    | none =>
      have Y (P : Tensor) (p : UpperSym (co f) P) :
          (∑ k, P (some i) k z * co f z k none) =
          ∑ k, P none k z * co f z k (some i) := by
        have L := congrArg (fun X : EndField => X z none (some i)) p
        simpa only [Subsidiary.trans,Matrix.transpose_apply,Pi.mul_apply,Matrix.mul_apply,tensorMatrix] using L
      have A := Y (E4 f) (upperSym_einstein (metric_smooth hf) (co_smooth hf)
        (metric_symm f) (metric_co hf))
      have B := Y (stress e μ f) (totalStress_upperSym (co_symm hf) _ _ _ _ _)
      rw [Fintype.sum_option,Fintype.sum_option] at A B
      simp only [D,R,mul_assoc,← Finset.mul_sum] at A
      have hn : co f z none none ≠ 0 :=
        div_ne_zero (by norm_num) (pow_ne_zero _ (hf.lapse z).ne')
      apply mul_right_cancel₀ hn
      linear_combination A - κ/2*B

#print axioms einstein_normal
#print axioms einstein_last_column
end EMKG.Full.Geometry.Charged.Jets.ADM.Bridge
