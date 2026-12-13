import BracketAlong
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}
open Geometry Geometry.Charged Geometry.Charged.Jets Geometry.Charged.Jets.ADM
open Geometry.Gowdy
variable {κ e μ τ : ℝ} {f : Fields} {s : Scalar} {b : Axis → Scalar}
open PreQ Metric ConstraintContact
variable {C : ℝ} {u : ∀ n : ℕ, ℝ → Phase (Grid n)}
variable {n : ℕ} {t : ℝ} {a d : Smear}
variable {r l : Scalar} {c : Axis → Scalar} {F K L : Observable} {J₁ J₂ : ℝ → ℝ}

def normalR (κ e : ℝ) (f : Fields) (s r : Scalar) (t : ℝ) :=
  spatialIntegral (normalCurrent κ e f s r) t

def mixedR (κ e μ : ℝ) (f : Fields) (b : Axis → Scalar) (s : Scalar) (t : ℝ) :=
  ∑ i, spatialIntegral (fun z => dx s i z * (b i z * ADM.H κ e μ f z)) t

def spatialR (κ e : ℝ) (f : Fields) (b c : Axis → Scalar) (t : ℝ) :=
  ∑ i, ∑ j, spatialIntegral (fun z => b i z * dx (c j) i z * M κ e f j z -
    c j z * dx (b i) j z * M κ e f i z) t

def gaugeR (e : ℝ) (f : Fields) (b : Axis → Scalar) (l : Scalar) (t : ℝ) :=
  ∑ i, spatialIntegral (fun z => dx l i z * (b i z * continuumGauss e f z)) t

theorem split_test (S : Test s) (z : SpaceTime) :
    (up S).lapse z - (down S).lapse z = s z := add_sub_cancel_left _ _

theorem split_dx (S : Test s) (i : Axis) (z : SpaceTime) :
    dx (up S).lapse i z - dx (down S).lapse i z = dx s i z := by
  have E : (fun w => (up S).lapse w - (down S).lapse w) = s := funext (split_test S)
  have A := (up S).good.left
  have B := (down S).good.left
  have H := (Gowdy.line_derivative (A.sub B) z (direction i)).unique
    ((Gowdy.line_derivative A z (direction i)).fun_sub
      (Gowdy.line_derivative B z (direction i)))
  rw [E] at H
  exact H.symm

theorem split_normal (p : Along κ e μ τ f u) (S : Test s) (R : Test r) (t : ℝ) :
    normalR κ e f (up S).lapse r t - normalR κ e f (down S).lapse r t =
      normalR κ e f s r t := by
  have U := (current_test κ e p.hf p.hp (up S).good R).left.continuous
  have D := (current_test κ e p.hf p.hp (down S).good R).left.continuous
  unfold normalR
  rw [← spatialIntegral_sub U D]
  congr 1
  funext z
  unfold normalCurrent
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold ADM.normalCovector
  have E : spatialD (up S).lapse z i - spatialD (down S).lapse z i = spatialD s z i :=
    split_dx S i z
  rw [← E,← split_test S z]
  ring

theorem normal_flip (κ e : ℝ) (f : Fields) (s r : Scalar) (t : ℝ) :
    normalR κ e f s r t = -normalR κ e f r s t := by
  have E : normalCurrent κ e f s r = fun z => -normalCurrent κ e f r s z := by
    funext z
    unfold normalCurrent
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold ADM.normalCovector
    ring
  simp only [normalR,E,spatialIntegral,MeasureTheory.integral_neg]

theorem split_mixed (p : Along κ e μ τ f u) (B : ∀ i, Test (b i)) (S : Test s) (t : ℝ) :
    mixedR κ e μ f b (up S).lapse t - mixedR κ e μ f b (down S).lapse t =
      mixedR κ e μ f b s t := by
  unfold mixedR
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have E := (B i).left.continuous.mul (H_smooth κ e μ p.hf).continuous
  refine (spatialIntegral_sub ((smooth_dx (up S).good.left i).continuous.mul E)
    ((smooth_dx (down S).good.left i).continuous.mul E) t).symm.trans ?_
  simp only [Pi.mul_apply,← sub_mul,split_dx]
#print axioms split_normal
end EMKG.Full.Algebra
