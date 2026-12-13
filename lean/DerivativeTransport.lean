import DerivativeVector

/-! Transporting constant-coefficient first-order vector identities and curls
through the common scalar multiplier. No state-specific basis was selected. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real ComplexConjugate ContDiff Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576


variable {α E F : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {u : Spatial → E}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def truncateVec (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (u : Spatial → E) (x : Spatial) :=
  ∑ i, truncateReal n w (fun z => b.coord i (u z)) x • b i

omit [FiniteDimensional ℝ E] in
theorem truncateVec_smooth (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (u : Spatial → E) : ContDiff ℝ ∞ (truncateVec b n w u) :=
  ContDiff.sum fun i _ =>
    (truncateReal_smooth n w (fun z => b.coord i (u z))).smul contDiff_const

theorem truncateReal_sub (n : ℕ) (w : Freq → ℝ) {f g : Spatial → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x : Spatial) :
    truncateReal n w (fun z => f z - g z) x =
      truncateReal n w f x - truncateReal n w g x := by
  simp only [truncateReal,sourceCoeff_sub hf hg,mul_sub,Finset.sum_sub_distrib,Complex.sub_re]

private theorem obs_apply (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (hu : Continuous u) (L : E →ₗ[ℝ] F) (ℓ : F →L[ℝ] ℝ) (x : Spatial) :
    ℓ (L (truncateVec b n w u x)) = truncateReal n w (fun z => ℓ (L (u z))) x :=
  truncateReal_lmap b n w hu (ℓ.toLinearMap.comp L) x

private theorem obs_smooth (hu : ContDiff ℝ ∞ u) (L : E →ₗ[ℝ] F) :
    ContDiff ℝ ∞ (fun z => L (u z)) :=
  (LinearMap.toContinuousLinearMap L).contDiff.comp hu

private theorem obs_deriv (hu : ContDiff ℝ ∞ u) (L : E →ₗ[ℝ] F)
    (ℓ : F →L[ℝ] ℝ) (d : Fin 3) (z : Spatial) :
    ℓ (fderiv ℝ (fun y => L (u y)) z (Pi.single d (1:ℝ))) =
      fderiv ℝ (fun y => ℓ (L (u y))) z (Pi.single d (1:ℝ)) := by
  exact congrArg (fun A : Spatial →L[ℝ] ℝ => A (Pi.single d (1:ℝ)))
    (ℓ.hasFDerivAt.comp z ((obs_smooth hu L).differentiable (by simp) z).hasFDerivAt).fderiv.symm

private theorem obs_deriv_cont (hu : ContDiff ℝ ∞ u) (L : E →ₗ[ℝ] F)
    (ℓ : F →L[ℝ] ℝ) (d : Fin 3) :
    Continuous (fun z => ℓ (fderiv ℝ (fun y => L (u y)) z (Pi.single d (1:ℝ)))) :=
  ℓ.continuous.comp (((obs_smooth hu L).continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem obs_filter (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x y, wrap x = wrap y → u x = u y)
    (L : E →ₗ[ℝ] F) (ℓ : F →L[ℝ] ℝ) (d : Fin 3) (x : Spatial) :
    ℓ (fderiv ℝ (fun y => L (truncateVec b n w u y)) x (Pi.single d (1:ℝ))) =
      truncateReal n w (fun z =>
        ℓ (fderiv ℝ (fun y => L (u y)) z (Pi.single d (1:ℝ)))) x := by
  rw [obs_deriv (truncateVec_smooth b n w u)]
  simp_rw [obs_apply b n w hu.continuous,obs_deriv hu]
  exact truncateReal_derivative n w (fun z => ℓ (L (u z))) (ℓ.contDiff.comp (obs_smooth hu L))
    (fun x y e => congrArg (fun v => ℓ (L v)) (hp x y e)) d x

theorem truncateReal_pair_vector (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x y, wrap x = wrap y → u x = u y)
    (L R : E →ₗ[ℝ] F) (d : Fin 3)
    (h : ∀ z, fderiv ℝ (fun y => L (u y)) z (Pi.single d (1:ℝ)) = R (u z))
    (x : Spatial) :
    fderiv ℝ (fun y => L (truncateVec b n w u y)) x (Pi.single d (1:ℝ)) =
      R (truncateVec b n w u x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R:=ℝ)).mpr
  intro ℓ
  rw [obs_filter b n w hu hp,obs_apply b n w hu.continuous]
  simp_rw [h]

theorem truncateReal_curl_vector (b : Module.Basis α ℝ E) (n : ℕ) (w : Freq → ℝ)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ x y, wrap x = wrap y → u x = u y)
    (L M R : E →ₗ[ℝ] F) (d e : Fin 3)
    (h : ∀ z, fderiv ℝ (fun y => L (u y)) z (Pi.single d (1:ℝ)) -
      fderiv ℝ (fun y => M (u y)) z (Pi.single e (1:ℝ)) = R (u z))
    (x : Spatial) :
    fderiv ℝ (fun y => L (truncateVec b n w u y)) x (Pi.single d (1:ℝ)) -
      fderiv ℝ (fun y => M (truncateVec b n w u y)) x (Pi.single e (1:ℝ)) =
      R (truncateVec b n w u x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R:=ℝ)).mpr
  intro ℓ
  rw [map_sub,obs_filter b n w hu hp,obs_filter b n w hu hp,obs_apply b n w hu.continuous,
    ← truncateReal_sub n w (obs_deriv_cont hu L ℓ d) (obs_deriv_cont hu M ℓ e)]
  simp_rw [← map_sub,h]

#print axioms truncateReal_pair_vector
#print axioms truncateReal_curl_vector
end EMKG.Uniform.Torus
