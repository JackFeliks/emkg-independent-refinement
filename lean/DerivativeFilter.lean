import DerivativeFourier

/-! A common real filter commutes with the spatial derivative. Even
filters give a real-valued synthesis without an extra projection. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real ComplexConjugate ContDiff Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Series

def truncateReal (n : ℕ) (w : Freq → ℝ) (f : Spatial → ℝ) (x : Spatial) :=
  (∑ k, phase x (mode n k) * ((w (mode n k) : ℂ) * sourceCoeff f (mode n k))).re

theorem truncateReal_smooth (n : ℕ) (w : Freq → ℝ) (f : Spatial → ℝ) :
    ContDiff ℝ ∞ (truncateReal n w f) := by
  have g (d : Freq) : ContDiff ℝ ∞ (fun x : Spatial => phase x d) := by
    unfold phase PositiveStep.argument
    change ContDiff ℝ ∞ (fun x : Spatial => Complex.exp (Complex.ofRealCLM
      (∑ j, (d j : ℝ) * x j) * Complex.I))
    fun_prop
  exact Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ => (g (mode n k)).mul contDiff_const)

theorem truncateReal_derivative (n : ℕ) (w : Freq → ℝ) (f : Spatial → ℝ)
    (hf : ContDiff ℝ ∞ f) (per : ∀ x y, wrap x = wrap y → f x = f y)
    (i : Fin 3) (x : Spatial) :
    fderiv ℝ (truncateReal n w f) x (Pi.single i (1:ℝ)) =
      truncateReal n w (fun z => fderiv ℝ f z (Pi.single i (1:ℝ))) x := by
  have he (t : ℝ) : line x i t = x + t • (Pi.single i (1:ℝ) : Spatial) := by
    funext j
    simp [Pi.single_apply,line,mul_ite]
  have hl : HasDerivAt (line x i) (Pi.single i (1:ℝ)) 0 := by
    rw [show line x i = _ from funext he]
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const
      (Pi.single i (1:ℝ) : Spatial)).const_add x
  have h := (((truncateReal_smooth n w f).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [he]))
  apply h.unique
  let c (k : Band n) := (w (mode n k) : ℂ) * sourceCoeff f (mode n k)
  let a (k : Band n) (t : ℝ) := phase (line x i t) (mode n k) * c k
  let r := fun z => fderiv ℝ f z (Pi.single i (1:ℝ))
  let da (k : Band n) := phase x (mode n k) * ((w (mode n k) : ℂ) * sourceCoeff r (mode n k))
  have hd (k : Band n) : HasDerivAt (a k) (da k) 0 := by
    have q := (phase_derivative (mode n k) x i).mul_const (c k)
    unfold da r
    rw [sourceCoeff_derivative f hf per]
    convert q using 1 <;> try rfl
    unfold c
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
    (HasDerivAt.fun_sum (u:=Finset.univ) fun k _ => hd k)

private def reflectBand (n : ℕ) : Band n ≃ Band n where
  toFun k := ⟨-k.val, by simpa only [norm_neg] using k.property⟩
  invFun k := ⟨-k.val, by simpa only [norm_neg] using k.property⟩
  left_inv k := Subtype.ext (neg_neg k.val)
  right_inv k := Subtype.ext (neg_neg k.val)

theorem truncateReal_im (n : ℕ) (w : Freq → ℝ) (hw : ∀ d, w (-d) = w d)
    (f : Spatial → ℝ) (x : Spatial) :
    (∑ k, phase x (mode n k) * ((w (mode n k) : ℂ) * sourceCoeff f (mode n k))).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [map_sum]
  conv => rhs; rw [← (reflectBand n).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have eq : mode n (reflectBand n k) = -mode n k := rfl
  have ch : phase x (-mode n k) = conj (phase x (mode n k)) := by
    rw [← character,← character,mFourier_neg]
  rw [eq,ch,hw,sourceCoeff_neg,map_mul,map_mul,Complex.conj_ofReal]
  rfl

#print axioms truncateReal_derivative
#print axioms truncateReal_im
end EMKG.Uniform.Torus
