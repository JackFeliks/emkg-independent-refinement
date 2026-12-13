import QuantumPoisson

/-! Infinitesimal prequantization on complex test functions in the symmetric
primitive. All identities are local in the phase point. -/
noncomputable section
namespace EMKG.Full.PreQ
open scoped ContDiff
open Complex
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 90000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {F G : E → ℝ} {ψ : E → ℂ} {z : E}


def ih (ℏ : ℝ) : ℂ := Complex.I * ℏ

def op (J : (E →L[ℝ] ℝ) →L[ℝ] E) (ℏ : ℝ) (F : E → ℝ)
    (ψ : E → ℂ) (z : E) : ℂ :=
  ↑(scalar F z) * ψ z - ih ℏ * fderiv ℝ ψ z (field J F z)

def comm (A B : (E → ℂ) → E → ℂ) (ψ : E → ℂ) (z : E) :=
  A (B ψ) z - B (A ψ) z

theorem scalar_complex_at (hF : ContDiffAt ℝ 2 F z) :
    HasFDerivAt (fun y => (scalar F y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (scalar F) z)) z :=
  Complex.ofRealCLM.hasFDerivAt.comp z (scalar_at hF).hasFDerivAt

theorem d_op (J : (E →L[ℝ] ℝ) →L[ℝ] E) (ℏ : ℝ)
    (hF : ContDiffAt ℝ 2 F z) (hψ : ContDiffAt ℝ 2 ψ z) (v : E) :
    fderiv ℝ (op J ℏ F ψ) z v =
      (scalar F z : ℂ) * fderiv ℝ ψ z v + ψ z * ↑(fderiv ℝ (scalar F) z v) -
        ih ℏ * (fderiv ℝ ψ z (J (second F z v)) +
          fderiv ℝ (fderiv ℝ ψ) z v (field J F z)) := by
  have P := (scalar_complex_at hF).mul (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have D := ((hessian_at hψ).clm_apply (field_at hF J)).const_mul (ih ℏ)
  rw [show fderiv ℝ (op J ℏ F ψ) z = _ from (P.sub D).fderiv]
  simp only [second, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    Complex.ofRealCLM_apply]

theorem dirac (hJ : SkewMap J) (ℏ : ℝ) (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) (hψ : ContDiffAt ℝ 2 ψ z) :
    comm (op J ℏ F) (op J ℏ G) ψ z = ih ℏ * op J ℏ (poisson J F G) ψ z := by
  unfold comm
  rw [op, d_op J ℏ hG hψ, op, op, d_op J ℏ hF hψ, op, op,
    field_poisson hJ hF hG, scalar_poisson hJ hF hG, map_sub, Complex.ofReal_sub,
    (hψ.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq (field J F z) (field J G z)]
  ring

#print axioms dirac
end EMKG.Full.PreQ
