import SpeedGrad

/-! A mixed increment on a compact convex chart. Working on the four
corners avoids any extension of the Hamiltonian beyond its domain. -/
noncomputable section
namespace EMKG.Full.Selector.Rect
open Set
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {L : ℝ}

def diff (f : E → F) (q d z : E) := f (q+d+z) - f (q+z) - f (q+d) + f q

structure Box (S : Set E) (q d z : E) : Prop where
  q0 : q ∈ S
  qd : q+d ∈ S
  qz : q+z ∈ S
  all : q+d+z ∈ S

def line (a b : E) (t : ℝ) := a + t • (b-a)

theorem line_deriv (a b : E) (t : ℝ) : HasDerivAt (line a b) (b-a) t := by
  have H := ((hasDerivAt_id' t).smul_const (b-a)).const_add a
  rw [one_smul] at H
  exact H

theorem line_bound {a b : E} {t M : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) : ‖line a b t‖ ≤ M := by
  have A : a ∈ Metric.closedBall (0:E) M := by simpa using ha
  have B : b ∈ Metric.closedBall (0:E) M := by simpa using hb
  simpa only [Metric.mem_closedBall, dist_zero_right, line] using
    (convex_closedBall (0:E) M).add_smul_sub_mem A B ht

theorem line_box {q d z q' d' z' : E} (hv : Convex ℝ S) (B : Box S q d z)
    (B' : Box S q' d' z') {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Box S (line q q' t) (line d d' t) (line z z' t) := by
  have add (a b c e : E) : line a b t + line c e t = line (a+c) (b+e) t := by
    unfold line; module
  constructor
  · exact hv.add_smul_sub_mem B.q0 B'.q0 ht
  · rw [add]; exact hv.add_smul_sub_mem B.qd B'.qd ht
  · rw [add]; exact hv.add_smul_sub_mem B.qz B'.qz ht
  · rw [add,add]; exact hv.add_smul_sub_mem B.all B'.all ht

theorem bound {q d z : E} (hv : Convex ℝ S)
    (hf : ∀ a ∈ S, DifferentiableAt ℝ f a)
    (hl : ∀ a ∈ S, ∀ b ∈ S, ‖fderiv ℝ f a - fderiv ℝ f b‖ ≤ L*‖a-b‖)
    (B : Box S q d z) : ‖diff f q d z‖ ≤ L*‖d‖*‖z‖ := by
  let a := fun t : ℝ => q+d+t • z
  let b := fun t : ℝ => q+t • z
  let g (t : ℝ) := f (a t) - f (b t)
  let D (t : ℝ) := (fderiv ℝ f (a t) - fderiv ℝ f (b t)) z
  have mema (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a t ∈ S := by
    simpa only [a, add_sub_cancel_left] using hv.add_smul_sub_mem B.qd B.all ht
  have memb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : b t ∈ S := by
    simpa only [b, add_sub_cancel_left] using hv.add_smul_sub_mem B.q0 B.qz ht
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (D t) t := by
    have da : HasDerivAt a z t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add (q+d)
    have db : HasDerivAt b z t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const z).const_add q
    exact ((hf _ (mema t ht)).hasFDerivAt.comp_hasDerivAt t da).fun_sub
      ((hf _ (memb t ht)).hasFDerivAt.comp_hasDerivAt t db)
  have bd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖D t‖ ≤ L*‖d‖*‖z‖ := by
    refine (ContinuousLinearMap.le_opNorm _ z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have L₁ := hl _ (mema t ht) _ (memb t ht)
    rwa [show a t - b t = d by unfold a b; abel] at L₁
  have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (dg s hs).hasDerivWithinAt) bd (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have eq : g 1 - g 0 = diff f q d z := by
    simp only [g,a,b,diff,one_smul,zero_smul,add_zero]
    abel
  rwa [eq,sub_zero,norm_one,mul_one] at H

#print axioms bound
end EMKG.Full.Selector.Rect
