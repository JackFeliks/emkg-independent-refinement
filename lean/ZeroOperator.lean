import SignedOutput
import EulerLaw

/-! The derivative of the zero slice uses space alone. The odd complementary
stencil has identically zero adjoint at zero. -/
noncomputable section
namespace EMKG.Full
open scoped ContDiff
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000

def collapsed (g : SignedPoint → OJet) (z : SpaceTime) := identifyT (g (0,z))

private theorem post_derivative {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (l : A →L[ℝ] A) {v : SpaceTime → A} (hv : ContDiff ℝ ∞ v) (z w : SpaceTime) :
    fderiv ℝ (l ∘ v) z w = l (fderiv ℝ v z w) := by
  rw [(l.hasFDerivAt.comp z ((hv.differentiable (by simp) _).hasFDerivAt)).fderiv]
  rfl

variable {g : SignedPoint → OJet} (hg : ContDiff ℝ ∞ g)
include hg

theorem derivative_collapsed (z : SpaceTime) (i : Axis) :
    spatialD (collapsed g) z i = identifyT (fderiv ℝ g (0,z) (0,direction i)) := by
  have H : ContDiff ℝ ∞ (fun y : SpaceTime => g (0,y)) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  rw [slice_derivative hg]
  exact post_derivative identifyT H z (direction i)

theorem vertexP_zero (z : SpaceTime) :
    vertexP g (0,z) = (euler (collapsed g) z).1.2 := by
  simp only [vertexP, euler, derivative_collapsed hg, collapsed, identifyT_apply,
    pullY, pullZ, back, front, neg_zero, signedQuotient_zero, Prod.fst_neg, Prod.snd_neg,
    Pi.neg_apply, neg_add_cancel, smul_zero, add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  module

theorem vertexScalarP_zero (z : SpaceTime) :
    vertexScalarP g (0,z) = (euler (collapsed g) z).2.2.2 := by
  simp only [vertexScalarP, euler, derivative_collapsed hg, collapsed, identifyT_apply,
    offset, back, neg_zero, zero_smul, add_zero, signedQuotient_zero, Prod.fst_neg,
    Prod.snd_neg, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem edgeE_zero (j : Axis) (z : SpaceTime) :
    edgeE g j (0,z) = (euler (collapsed g) z).2.2.1 j := by
  simp only [edgeE, euler, derivative_collapsed hg, collapsed, identifyT_apply, back,
    neg_zero, signedQuotient_zero, Prod.snd_neg, Pi.neg_apply,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

theorem signedAt_zero (h : ℝ) (z : SpaceTime) :
    signedAt g h (0,z) = stagger (euler (collapsed g)) h z := by
  simp only [signedAt,offset,sub_zero,stagger]
  exact Prod.ext (Prod.ext rfl (vertexP_zero hg z))
    (Prod.ext (Prod.ext rfl rfl) (Prod.ext (funext fun j => edgeE_zero hg j _)
      (vertexScalarP_zero hg z)))

#print axioms signedAt_zero
end EMKG.Full
