import MatterDivergence

/-! Divergence of the kinetic stress of an arbitrary real one-form. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Finset
set_option maxHeartbeats 1500000

abbrev OneForm := Index → Field

def col (w : OneForm) : EndField := fun z a b => if b=none then w a z else 0

def raiseOne (Q : EndField) (w : OneForm) (a : Index) (z : SpaceTime) :=
  ∑ b, Q z a b * w b z

def oneD (Γ : Index → EndField) (i : Index) (w : OneForm) (a : Index) (z : SpaceTime) :=
  coordD i (w a) z - ∑ b, Γ i z b a * w b z

def divOne (Γ : Index → EndField) (Q : EndField) (w : OneForm) (z : SpaceTime) :=
  ∑ a, raiseOne Q (oneD Γ a w) a z

private theorem smooth_col {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a)) :
    smoothEnd (col w) := by
  intro a b
  by_cases h : b=none <;> simp only [col,h,if_true,if_false] <;> first | exact hw a | exact contDiff_const

theorem col_raise (Q : EndField) (w : OneForm) : Q * col w = col (raiseOne Q w) := by
  funext z a b
  by_cases h : b=none <;> simp [col,raiseOne,Matrix.mul_apply,h]

theorem col_pair (w v : OneForm) (a b : Index) (z : SpaceTime) :
    (col w * trans (col v)) z a b = w a z * v b z := by
  simp [col,trans,Matrix.mul_apply,ite_mul,mul_ite]

private theorem col_derivative (Γ : Index → EndField) (w : OneForm)
    (i : Index) : md i (col w) - trans (Γ i) * col w = col (oneD Γ i w) := by
  funext z a b
  by_cases h : b=none
  · simp [col,md,trans,oneD,h,Matrix.mul_apply]
  · simp [col,md,trans,h,Matrix.mul_apply,coordD_fderiv i (differentiable_const (0:ℝ))]

def dyad (Q : EndField) (w : OneForm) : EndField := Q * col w * trans (col w)

theorem dyad_component (Q : EndField) (w : OneForm) (a j : Index) (z : SpaceTime) :
    dyad Q w z a j = raiseOne Q w a z * w j z := by
  rw [dyad,col_raise,col_pair]

private theorem dyad_deriv (Γ : Index → EndField) {Q : EndField} (hq : smoothEnd Q)
    (hc : ParallelInverse Γ Q) {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a)) (i : Index) :
    covExterior Γ i (dyad Q w) =
        Q * col (oneD Γ i w) * trans (col w) + Q * col w * trans (col (oneD Γ i w)) := by
  have hw' := smooth_col hw
  unfold covExterior dyad
  rw [md_mul (hq.mul hw') hw'.trans,md_mul hq hw',hc i,← col_derivative Γ w i]
  simp only [trans_sub,trans_mul,trans_trans,trans_md]
  noncomm_ring

private theorem dyad_traceD (Γ : Index → EndField) {Q : EndField} (hq : smoothEnd Q)
    (hc : ParallelInverse Γ Q) (hs : trans Q = Q) {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (j : Index) (z : SpaceTime) :
    coordD j (fun y => (dyad Q w y).trace) z =
    2 * ∑ a, raiseOne Q w a z * oneD Γ j w a z := by
  have smooth : smoothEnd (dyad Q w) := (hq.mul (smooth_col hw)).mul (smooth_col hw).trans
  have H := trace_mixedD Γ (matrixComponents (dyad Q w))
    (fun a b => (smooth a b).differentiable (by simp)) j z
  simp only [mixedD_matrix] at H
  change (covExterior Γ j (dyad Q w) z).trace = coordD j (fun y => (dyad Q w y).trace) z at H
  rw [← H,dyad_deriv Γ hq hc hw,Pi.add_apply,Matrix.trace_add]
  have sym : (Q z).transpose = Q z := congrFun hs z
  have cycle (v : OneForm) :
      ((Q * col v * trans (col w)) z).trace = ((Q * col w * trans (col v)) z).trace := by
    simp only [Pi.mul_apply,trans]
    rw [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,sym, ← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  rw [cycle (oneD Γ j w), col_raise,← two_mul]
  simp only [Matrix.trace,Matrix.diag_apply,col_pair]

def oneStress (Q : EndField) (w : OneForm) : Tensor :=
  matrixComponents (dyad Q w - central (fun z => (dyad Q w z).trace*(1/2)))

theorem oneStress_eq (Q : EndField) (w : OneForm) (a j : Index) (z : SpaceTime) :
    oneStress Q w a j z = raiseOne Q w a z * w j z -
      (if a=j then (∑ b, raiseOne Q w b z * w b z)/2 else 0) := by
  simp only [oneStress,matrixComponents,Pi.sub_apply,Matrix.sub_apply,central,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,Matrix.trace, Matrix.diag_apply,dyad_component]
  split <;> simp_all
  ring

/-- The non-gradient contribution is the exterior derivative of w. -/
theorem oneStress_divergence (Γ : Index → EndField) (ht : TorsionFree Γ)
    {Q : EndField} (hq : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    {w : OneForm} (hw : ∀ a, ContDiff ℝ ∞ (w a)) (j : Index) (z : SpaceTime) :
    (∑ a, mixedD Γ (oneStress Q w) a a j z) =
    divOne Γ Q w z * w j z +
    ∑ a, raiseOne Q w a z * (coordD a (w j) z - coordD j (w a) z) := by
  let M := dyad Q w
  let n : Field := fun y => (M y).trace
  have hM : smoothEnd M := (hq.mul (smooth_col hw)).mul (smooth_col hw).trans
  have hn : ContDiff ℝ ∞ n := ContDiff.sum (fun a _ => hM a a)
  have hc' : smoothEnd (central (fun y => n y * (1/2))) := central_smooth (hn.mul contDiff_const)
  have comp (a : Index) : mixedD Γ (oneStress Q w) a a j z =
      raiseOne Q (oneD Γ a w) a z * w j z + raiseOne Q w a z * oneD Γ a w j z -
      (if a=j then coordD a n z * (1/2) else 0) := by
    change mixedD Γ (matrixComponents (M - central _)) a a j z = _
    rw [mixedD_matrix]
    have sub : covExterior Γ a (M - central (fun y => n y * (1/2))) =
        covExterior Γ a M - covExterior Γ a (central (fun y => n y * (1/2))) := by
      unfold covExterior
      rw [md_sub hM hc']
      noncomm_ring
    rw [sub,central_derivative Γ (hn.mul contDiff_const),show M=dyad Q w from rfl,dyad_deriv Γ hq hc hw]
    simp only [col_raise,Pi.sub_apply,Matrix.sub_apply,Pi.add_apply,Matrix.add_apply,col_pair,
      central,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,partial_mul_const hn]
    by_cases h : a=j <;> simp [h]
  simp_rw [comp,sum_sub_distrib,sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ,if_true]
  have dn : coordD j n z = 2 * ∑ a, raiseOne Q w a z * oneD Γ j w a z :=
    dyad_traceD Γ hq hc hs hw j z
  rw [dn,← sum_mul]
  have hcurl (a : Index) : oneD Γ a w j z - oneD Γ j w a z =
      coordD a (w j) z - coordD j (w a) z := by
    unfold oneD
    simp_rw [ht a j z]
    ring
  simp_rw [← hcurl, mul_sub, sum_sub_distrib]
  unfold divOne
  ring

end EMKG.Full.Geometry.Subsidiary
