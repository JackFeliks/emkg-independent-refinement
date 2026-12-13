import BianchiCurvature

/-! Raise the second endomorphism index using a parallel inverse metric.
Metric compatibility and commutation of derivatives imply upper-pair skew
symmetry directly for the curvature of this connection. -/
noncomputable section
namespace EMKG.Full.Geometry.Subsidiary
open scoped Matrix ContDiff
set_option maxHeartbeats 1800000

def trans (F : EndField) : EndField := fun z => (F z)ᵀ
theorem trans_mul (F G : EndField) : trans (F*G) = trans G * trans F := by
  funext z; exact Matrix.transpose_mul _ _
theorem trans_add (F G : EndField) : trans (F+G) = trans F + trans G := rfl
theorem trans_sub (F G : EndField) : trans (F-G) = trans F - trans G := rfl
theorem trans_neg (F : EndField) : trans (-F) = -trans F := rfl
theorem trans_md (F : EndField) (i : Index) : trans (md i F) = md i (trans F) := rfl
theorem trans_trans (F : EndField) : trans (trans F) = F := rfl
theorem smoothEnd.trans {F : EndField} (h : smoothEnd F) : smoothEnd (trans F) :=
  fun i j => h j i
theorem smoothEnd.neg {F : EndField} (h : smoothEnd F) : smoothEnd (-F) :=
  fun i j => (h i j).neg
theorem md_neg {F : EndField} (h : smoothEnd F) (i : Index) : md i (-F) = -md i F := by
  funext z a b
  simp only [md,Pi.neg_apply,Matrix.neg_apply]
  rw [scalarD_eq (h a b).neg,scalarD_eq (h a b)]
  exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L (axisVector i))
    (((h a b).differentiable (by simp) z).hasFDerivAt.fun_neg).fderiv

def ParallelInverse (Γ : Index → EndField) (Q : EndField) : Prop :=
  ∀ i, md i Q = -(Γ i * Q + Q * trans (Γ i))

theorem curvature_parallel {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (i j : Index) :
    curvatureForm Γ i j * Q + Q * trans (curvatureForm Γ i j) = 0 := by
  have e (k l : Index) : md k (md l Q) =
      -(md k (Γ l)*Q + Γ l*md k Q + (md k Q*trans (Γ l) + Q*md k (trans (Γ l)))) := by
    rw [hc l,md_neg (((hΓ l).mul hQ).add (hQ.mul (hΓ l).trans)),
      md_add ((hΓ l).mul hQ) (hQ.mul (hΓ l).trans),md_mul (hΓ l) hQ,md_mul hQ (hΓ l).trans]
  have h := md_commute hQ i j
  rw [e i j,e j i,hc i,hc j] at h
  simp only [curvatureForm,trans_sub,trans_add,trans_mul,trans_md]
  linear_combination (norm := noncomm_ring) -h

def raisedCurvature (Γ : Index → EndField) (Q : EndField) (j k : Index) : EndField :=
  curvatureForm Γ j k * Q

theorem raised_skew_upper {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (hs : trans Q = Q)
    (j k : Index) : trans (raisedCurvature Γ Q j k) = -raisedCurvature Γ Q j k := by
  unfold raisedCurvature
  rw [trans_mul,hs]
  exact eq_neg_of_add_eq_zero_right (curvature_parallel hΓ hQ hc j k)

theorem raised_skew_lower (Γ : Index → EndField) (Q : EndField) (j k : Index) :
    raisedCurvature Γ Q j k = -raisedCurvature Γ Q k j := by
  unfold raisedCurvature
  rw [curvature_skew Γ j k,neg_mul]

theorem smoothCurvature {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i)) (j k : Index) :
    smoothEnd (curvatureForm Γ j k) :=
  ((((hΓ k).md j).sub ((hΓ j).md k)).add ((hΓ j).mul (hΓ k))).sub ((hΓ k).mul (hΓ j))

def upperD (Γ : Index → EndField) (i : Index) (F : EndField) : EndField :=
  md i F + Γ i * F + F * trans (Γ i)

theorem raised_covExterior {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (i j k : Index) :
    upperD Γ i (raisedCurvature Γ Q j k) = covExterior Γ i (curvatureForm Γ j k) * Q := by
  unfold upperD raisedCurvature covExterior
  rw [md_mul (smoothCurvature hΓ j k) hQ,hc i]
  noncomm_ring

theorem raised_bianchi {Γ : Index → EndField} (hΓ : ∀ i, smoothEnd (Γ i))
    {Q : EndField} (hQ : smoothEnd Q) (hc : ParallelInverse Γ Q) (i j k : Index) :
    upperD Γ i (raisedCurvature Γ Q j k) + upperD Γ j (raisedCurvature Γ Q k i) +
      upperD Γ k (raisedCurvature Γ Q i j) = 0 := by
  simp only [raised_covExterior hΓ hQ hc,← add_mul,bianchi_second Γ hΓ,zero_mul]

#print axioms curvature_parallel
#print axioms raised_skew_upper
#print axioms raised_bianchi
end EMKG.Full.Geometry.Subsidiary
