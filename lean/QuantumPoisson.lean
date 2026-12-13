import Symplectic

/-! A constant skew map from covectors to vectors defines our Poisson convention.
For the full grid we use the exact inverse of its canonical pairing. -/
noncomputable section
namespace EMKG.Full.PreQ
open scoped ContDiff
open Complex
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 90000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {F G : E → ℝ} {ψ : E → ℂ} {z : E}


def SkewMap (J : (E →L[ℝ] ℝ) →L[ℝ] E) : Prop :=
  ∀ p q : E →L[ℝ] ℝ, p (J q) = -q (J p)

def field (J : (E →L[ℝ] ℝ) →L[ℝ] E) (F : E → ℝ) (z : E) : E :=
  J (fderiv ℝ F z)

def poisson (J : (E →L[ℝ] ℝ) →L[ℝ] E) (F G : E → ℝ) (z : E) : ℝ :=
  fderiv ℝ F z (field J G z)

theorem skew_grid {ι : Type} [Fintype ι] : SkewMap (raiseOmega (G:=ι)) := by
  intro p q
  exact (omega_raise p _).symm.trans ((skew _ _).trans (congrArg Neg.neg (omega_raise q _)))

theorem omega_field {ι : Type} [Fintype ι] (F : Phase ι → ℝ) (z v : Phase ι) :
    omega (field raiseOmega F z) v = fderiv ℝ F z v := omega_raise _ _

theorem poisson_eq {ι : Type} [Fintype ι] (F G : Phase ι → ℝ) (z : Phase ι) :
    poisson raiseOmega F G z = omega (field raiseOmega F z) (field raiseOmega G z) :=
  (omega_raise _ _).symm

theorem skew_poisson (hJ : SkewMap J) (F G : E → ℝ) (z : E) :
    poisson J F G z = -poisson J G F z := hJ _ _

theorem hessian_at {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : E → A} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
  ((hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

theorem field_at (hF : ContDiffAt ℝ 2 F z) (J : (E →L[ℝ] ℝ) →L[ℝ] E) :
    HasFDerivAt (field J F) (J.comp (fderiv ℝ (fderiv ℝ F) z)) z :=
  J.hasFDerivAt.comp z (hessian_at hF)

def second (F : E → ℝ) (z v : E) := fderiv ℝ (fderiv ℝ F) z v

theorem d_poisson (hJ : SkewMap J) (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) :
    fderiv ℝ (poisson J F G) z = second F z (field J G z) - second G z (field J F z) := by
  have B := (hessian_at hF).clm_apply (field_at hG J)
  unfold poisson
  rw [B.fderiv]
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, sub_apply, second]
  rw [hJ, (hF.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq v (field J G z),
    (hG.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq v (J (fderiv ℝ F z))]
  simp only [field,sub_eq_add_neg,add_comm]

theorem field_poisson (hJ : SkewMap J) (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) :
    field J (poisson J F G) z =
    J (second F z (field J G z)) - J (second G z (field J F z)) := by
  rw [field,d_poisson hJ hF hG,map_sub]

/-- Symmetric primitive of the canonical form. -/
def scalar (F : E → ℝ) (z : E) := F z - (1/2 : ℝ) * fderiv ℝ F z z

theorem scalar_at (hF : ContDiffAt ℝ 2 F z) :
    DifferentiableAt ℝ (scalar F) z :=
  (hF.differentiableAt (by norm_num)).sub
    (((hessian_at hF).clm_apply (hasFDerivAt_id z)).const_mul (1/2:ℝ)).differentiableAt

theorem d_scalar (hF : ContDiffAt ℝ 2 F z) (v : E) :
    fderiv ℝ (scalar F) z v =
      (fderiv ℝ F z v - second F z v z)/2 := by
  have D := (hF.differentiableAt (by norm_num)).hasFDerivAt.sub
    (((hessian_at hF).clm_apply (hasFDerivAt_id z)).const_mul (1/2:ℝ))
  rw [show fderiv ℝ (scalar F) z = _ from D.fderiv]
  simp only [second, sub_apply, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

theorem scalar_poisson (hJ : SkewMap J) (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) :
    scalar (poisson J F G) z =
      fderiv ℝ (scalar F) z (field J G z) - fderiv ℝ (scalar G) z (field J F z) := by
  rw [scalar, d_poisson hJ hF hG, sub_apply,
    d_scalar hF, d_scalar hG, show fderiv ℝ G z (field J F z) = -poisson J F G z from
      skew_poisson hJ G F z]
  unfold poisson
  ring

#print axioms d_poisson
#print axioms scalar_poisson
end EMKG.Full.PreQ
