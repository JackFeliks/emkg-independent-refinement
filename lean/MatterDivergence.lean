import BianchiContracted

/-! Electromagnetic stress and its divergence in general spacetime coordinates.
We use F_ab = ∂_a A_b - ∂_b A_a and define the source by ∇_a F^{ab} = J^b. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
open Finset
set_option maxHeartbeats 1500000

def faraday (A : Index → Field) : EndField :=
  fun z a b => coordD a (A b) z - coordD b (A a) z

theorem smooth_faraday {A : Index → Field} (hA : ∀ a, ContDiff ℝ ∞ (A a)) :
    smoothEnd (faraday A) :=
  fun a b => (smooth_coordD (hA b) a).sub (smooth_coordD (hA a) b)

theorem faraday_skew (A : Index → Field) : trans (faraday A) = -faraday A := by
  funext z a b
  simp only [trans, Matrix.transpose_apply, faraday, Pi.neg_apply, Matrix.neg_apply]
  ring

theorem partial_sub {f g : Field} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Index) (z : SpaceTime) :
    coordD i (fun z => f z-g z) z = coordD i f z - coordD i g z := by
  simp only [scalarD_eq (hf.sub hg),scalarD_eq hf,scalarD_eq hg]
  rw [((hf.differentiable (by simp) z).hasFDerivAt.fun_sub
    (hg.differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

theorem faraday_closed {A : Index → Field} (hA : ∀ a, ContDiff ℝ ∞ (A a))
    (a b c : Index) (z : SpaceTime) :
    md a (faraday A) z b c + md b (faraday A) z c a + md c (faraday A) z a b = 0 := by
  unfold md faraday
  simp_rw [partial_sub (smooth_coordD (hA _) _) (smooth_coordD (hA _) _)]
  rw [coordD_swap (hA c) a b,coordD_swap (hA b) a c,coordD_swap (hA a) b c]
  ring

/-- Covariant derivative of a two-covariant tensor. -/
def lowerD (Γ : Index → EndField) (i : Index) (F : EndField) : EndField :=
  md i F - trans (Γ i) * F - F * Γ i

private theorem lower_skew {Γ : Index → EndField} {F : EndField} (hf : smoothEnd F)
    (hs : trans F = -F) (i : Index) : trans (lowerD Γ i F) = -lowerD Γ i F := by
  simp only [lowerD,trans_sub,trans_mul,trans_trans,trans_md,hs,md_neg hf]
  noncomm_ring

theorem covariant_faraday_closed (Γ : Index → EndField) (ht : TorsionFree Γ)
    {A : Index → Field} (hA : ∀ a, ContDiff ℝ ∞ (A a)) (a b c : Index) (z : SpaceTime) :
    lowerD Γ a (faraday A) z b c + lowerD Γ b (faraday A) z c a +
      lowerD Γ c (faraday A) z a b = 0 := by
  let F := faraday A
  have skew (v w : Index) : F z v w = -F z w v :=
    congrArg (fun M : EndField => M z w v) (faraday_skew A)
  have f := faraday_closed hA a b c z
  change lowerD Γ a F z b c + lowerD Γ b F z c a + lowerD Γ c F z a b = 0
  change md a F z b c + md b F z c a + md c F z a b = 0 at f
  have cancel (u v w : Index) :
      ∑ l, (Γ u z l v * F z l w) = -(∑ l, F z w l * Γ v z l u) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    rw [ht u v z l,skew l w]
    ring
  simp only [lowerD, Pi.sub_apply, Matrix.sub_apply,Pi.mul_apply,Matrix.mul_apply,trans,
    Matrix.transpose_apply]
  rw [cancel a b c,cancel b c a,cancel c a b]
  linarith

def raiseFaraday (Q F : EndField) : EndField := Q * F * Q

private theorem raise_deriv (Γ : Index → EndField) {Q F : EndField} (hq : smoothEnd Q)
    (hf : smoothEnd F) (hc : ParallelInverse Γ Q) (i : Index) :
    upperD Γ i (raiseFaraday Q F) = raiseFaraday Q (lowerD Γ i F) := by
  unfold raiseFaraday upperD lowerD
  rw [md_mul (hq.mul hf) hq,md_mul hq hf,hc i]
  noncomm_ring

private theorem raised_skew {Q F : EndField} (hs : trans Q = Q) (hf : trans F = -F) :
    trans (raiseFaraday Q F) = -raiseFaraday Q F := by
  simp only [raiseFaraday,trans_mul,hs,hf]
  noncomm_ring

private theorem contraction_deriv (Γ : Index → EndField) {U F : EndField}
    (hu : smoothEnd U) (hf : smoothEnd F) (i : Index) :
    covExterior Γ i (U * F) = upperD Γ i U * F + U * lowerD Γ i F := by
  unfold covExterior upperD lowerD
  rw [md_mul hu hf]
  noncomm_ring

def matrixComponents (M : EndField) : Tensor := fun a b z => M z a b

theorem mixedD_matrix (Γ : Index → EndField) (M : EndField) (i a j : Index)
    (z : SpaceTime) : mixedD Γ (matrixComponents M) i a j z = covExterior Γ i M z a j := by
  simp only [mixedD,matrixComponents,covExterior,md,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,sum_sub_distrib]
  rw [add_sub_assoc]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _

def central (f : Field) : EndField := fun z => f z • (1 : Matrix Index Index ℝ)

theorem partial_mul_const {f : Field} (hf : ContDiff ℝ ∞ f) (c : ℝ)
    (i : Index) (z : SpaceTime) : coordD i (fun w => f w * c) z = coordD i f z * c := by
  rw [coordD_product (hf.differentiable (by simp)) (differentiable_const c)]
  simp [coordD_fderiv i (differentiable_const c)]

theorem central_smooth {f : Field} (hf : ContDiff ℝ ∞ f) : smoothEnd (central f) :=
  fun _ _ => hf.mul contDiff_const

theorem central_derivative (Γ : Index → EndField) {f : Field} (hf : ContDiff ℝ ∞ f)
    (i : Index) : covExterior Γ i (central f) = central (coordD i f) := by
  have hd : md i (central f) = central (coordD i f) := by
    funext z a b
    exact partial_mul_const hf _ i z
  unfold covExterior
  rw [hd]
  funext z
  simp [central]

/-- Mixed Maxwell stress T^a_j = F^{ab} F_{jb} - δ^a_j F^{bc}F_{bc}/4.
The trace of U * F has the opposite sign to F^{bc}F_{bc}. -/
def emStress (Q F : EndField) : Tensor :=
  let M := raiseFaraday Q F * F
  matrixComponents (central (fun z => (M z).trace * (1/4)) - M)

def maxwellSource (Γ : Index → EndField) (Q F : EndField) (b : Index) (z : SpaceTime) : ℝ :=
  ∑ a, upperD Γ a (raiseFaraday Q F) z a b

private theorem invariant_derivative (Γ : Index → EndField) {Q F : EndField}
    (hq : smoothEnd Q) (hf : smoothEnd F) (hc : ParallelInverse Γ Q) (j : Index)
    (z : SpaceTime) :
    coordD j (fun w => ((raiseFaraday Q F * F) w).trace) z =
    2 * ∑ a, ∑ b, raiseFaraday Q F z a b * lowerD Γ j F z b a := by
  let U := raiseFaraday Q F
  let M := U * F
  have hU : smoothEnd U := (hq.mul hf).mul hq
  have hM : smoothEnd M := hU.mul hf
  have H := trace_mixedD Γ (matrixComponents M)
    (fun a b => (hM a b).differentiable (by simp)) j z
  simp only [mixedD_matrix] at H
  change _ = 2 * ∑ a, ∑ b, U z a b * lowerD Γ j F z b a
  change (covExterior Γ j M z).trace = coordD j (fun w => (M w).trace) z at H
  rw [← H]
  dsimp only [M]
  rw [contraction_deriv Γ hU hf]
  have cycle : ((upperD Γ j U * F) z).trace = ((U * lowerD Γ j F) z).trace := by
    change ((upperD Γ j (raiseFaraday Q F) * F) z).trace = _
    rw [raise_deriv Γ hq hf hc]
    simp only [U,raiseFaraday,Pi.mul_apply]
    rw [Matrix.mul_assoc (Q z * lowerD Γ j F z),Matrix.mul_assoc (Q z * F z),
      Matrix.trace_mul_comm]
  change ((upperD Γ j U * F) z + (U * lowerD Γ j F) z).trace = _
  rw [Matrix.trace_add,cycle]
  simp only [Pi.mul_apply,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  ring

private theorem contracted_faraday (Γ : Index → EndField) (ht : TorsionFree Γ)
    {A : Index → Field} (hA : ∀ a, ContDiff ℝ ∞ (A a))
    {U : EndField} (hu : trans U = -U) (j : Index) (z : SpaceTime) :
    2 * (∑ a, ∑ b, U z a b * lowerD Γ a (faraday A) z b j) =
    ∑ a, ∑ b, U z a b * lowerD Γ j (faraday A) z b a := by
  let F := faraday A
  have sw (a b : Index) : U z b a = -U z a b :=
    congrArg (fun M : EndField => M z a b) hu
  have ds (i a b : Index) : lowerD Γ i F z b a = -lowerD Γ i F z a b :=
    congrArg (fun M : EndField => M z a b) (lower_skew (Γ := Γ) (smooth_faraday hA) (faraday_skew A) i)
  have elem (a b : Index) :
      U z a b * lowerD Γ a F z b j + U z b a * lowerD Γ b F z a j =
      U z a b * lowerD Γ j F z b a := by
    have H := covariant_faraday_closed Γ ht hA a b j z
    change lowerD Γ a F z b j + lowerD Γ b F z j a + lowerD Γ j F z a b = 0 at H
    rw [sw a b,ds b j a,ds j a b]
    linear_combination U z a b * H
  have h := sum_congr (s₁ := Finset.univ) rfl fun a _ =>
    sum_congr (s₁ := Finset.univ) rfl fun b _ => elem a b
  simp only [sum_add_distrib] at h
  have s : (∑ a, ∑ b, U z b a * lowerD Γ b F z a j) =
      ∑ a, ∑ b, U z a b * lowerD Γ a F z b j := sum_comm
  rw [s,← two_mul] at h
  exact h

/-- Maxwell's stress divergence in a smooth torsion-free metric-compatible
chart. With ∇ₐF^{ab} = Jᵇ the lower-index force is +F_{jb}Jᵇ. -/
theorem maxwell_stress_divergence (Γ : Index → EndField) (ht : TorsionFree Γ)
    {Q : EndField} (hq : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    {A : Index → Field} (hA : ∀ b, ContDiff ℝ ∞ (A b)) (J : Index → Field)
    (j : Index) (z : SpaceTime) (hm : ∀ b, maxwellSource Γ Q (faraday A) b z = J b z) :
    (∑ a, mixedD Γ (emStress Q (faraday A)) a a j z) =
    ∑ b, faraday A z j b * J b z := by
  let F := faraday A
  let U := raiseFaraday Q F
  let M := U * F
  let norm : Field := fun y => (M y).trace
  have hF : smoothEnd F := smooth_faraday hA
  have hU : smoothEnd U := (hq.mul hF).mul hq
  have hM : smoothEnd M := hU.mul hF
  have hn : ContDiff ℝ ∞ norm := ContDiff.sum (fun a _ => hM a a)
  have hc' : smoothEnd (central (fun y => norm y * (1/4))) := central_smooth (hn.mul contDiff_const)
  have mD (a : Index) : mixedD Γ (emStress Q F) a a j z =
      ((if a=j then coordD a norm z * (1/4) else 0) -
      (∑ b, upperD Γ a U z a b * F z b j) - ∑ b, U z a b * lowerD Γ a F z b j) := by
    change mixedD Γ (matrixComponents (central _ - M)) a a j z = _
    rw [mixedD_matrix]
    have sub : covExterior Γ a (central (fun y => norm y * (1/4)) - M) =
        covExterior Γ a (central (fun y => norm y * (1/4))) - covExterior Γ a M := by
      unfold covExterior
      rw [md_sub hc' hM]
      noncomm_ring
    rw [sub,central_derivative Γ (hn.mul contDiff_const),show M=U*F from rfl,contraction_deriv Γ hU hF]
    simp only [central,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Matrix.sub_apply,Matrix.add_apply,
      Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,partial_mul_const hn]
    by_cases h : a=j <;> simp [h] <;> ring
  change (∑ a, mixedD Γ (emStress Q F) a a j z) = ∑ b, F z j b * J b z
  simp_rw [mD,sum_sub_distrib]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ,if_true]
  have hnorm : coordD j norm z = 2 * ∑ a, ∑ b, U z a b * lowerD Γ j F z b a :=
    invariant_derivative Γ hq hF hc j z
  have cf := contracted_faraday Γ ht hA (raised_skew hs (faraday_skew A)) j z
  change 2 * (∑ a, ∑ b, U z a b * lowerD Γ a F z b j) =
    ∑ a, ∑ b, U z a b * lowerD Γ j F z b a at cf
  have force : (∑ a, ∑ b, upperD Γ a U z a b * F z b j) =
      -(∑ b, F z j b * J b z) := by
    rw [sum_comm,← sum_neg_distrib]
    apply sum_congr rfl
    intro b _
    rw [← sum_mul]
    have sk : F z b j = -F z j b :=
      congrArg (fun M : EndField => M z j b) (faraday_skew A)
    rw [sk,← hm b]
    change _ = -(F z j b * ∑ a, upperD Γ a U z a b)
    ring
  linarith only [hnorm,cf,force]

end EMKG.Full.Geometry.Subsidiary
