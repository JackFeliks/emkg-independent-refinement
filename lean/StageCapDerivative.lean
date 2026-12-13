import ResidualUniform

/-! Termwise spatial differentiation of an infinite controlled Fourier
series. One power of the Sobolev weight pays for the multiplier. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N)
open GravityEquation (rebuild coupledSource)
variable {u v : Spatial → State} {κ e m : ℝ}
variable {A : ℝ} {a : Freq → ℂ}

def derivativeSpectrum (i : Fin 3) (a : Freq → ℂ) (d : Freq) :=
  (((d i:ℝ):ℂ) * Complex.I) * a d

theorem derivativeSpectrum_cap (i : Fin 3) (h : Cap (s+1) a A) :
    Cap s (derivativeSpectrum i a) A := by
  refine ⟨h.1,fun Ω => le_trans ?_ (h.2 Ω)⟩
  refine Finset.sum_le_sum fun d _ => pow_le_pow_left₀
    (mul_nonneg (wt_pos s d).le (norm_nonneg _)) ?_ 2
  simp only [derivativeSpectrum,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Int.norm_cast_real,← mul_assoc,show wt (s+1) d = wt s d * (1+‖d‖) by simp [wt,pow_succ]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_le_pi_norm d i).trans (le_add_of_nonneg_left zero_le_one)) (wt_pos s d).le)
    (norm_nonneg _)

theorem derivativeSpectrum_synth (i : Fin 3) (h : Cap (s+1) a A) (hs : 4 ≤ s)
    (x : Spatial) :
    HasDerivAt (fun t => synth a (line x i t)) (synth (derivativeSpectrum i a) x) 0 := by
  obtain ⟨C,_,m⟩ := moment_exists
  have sm : Summable (fun d => ‖derivativeSpectrum i a d‖) := by
    simpa only [norm_smul,phase,Complex.norm_exp_ofReal_mul_I,one_mul] using
      ((derivativeSpectrum_cap i h).absolute m hs x).1
  let g (d : Freq) (t : ℝ) := phase (line x i t) d • a d
  let v (d : Freq) (t : ℝ) := phase (line x i t) d • derivativeSpectrum i a d
  have hg (d t) : HasDerivAt (g d) (v d t) t := by
    have k : HasDerivAt (fun r : ℝ => PositiveStep.argument d (line x i r)) (d i:ℝ) t := by
      simp_rw [argument_line]
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (d i:ℝ)).const_add
        (PositiveStep.argument d x)
    unfold g v derivativeSpectrum
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    exact (k.ofReal_comp.mul_const Complex.I).cexp.mul_const (a d)
  have bd (d t) : ‖v d t‖ ≤ ‖derivativeSpectrum i a d‖ := by
    simp only [v,norm_smul,phase,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  have h0 : Summable (fun d => g d 0) := ((cap_lower h).absolute m hs (line x i 0)).1.of_norm
  have e : line x i 0 = x := by ext; simp [line]
  have hd := hasDerivAt_tsum sm hg bd h0 0
  simp only [v,e] at hd
  exact hd

theorem controlled_derivative {ι : Type} {δ : ι → ι → ℝ} {w : ι → Spatial → State}
    (hs : 4 ≤ s) (h : Variation.VC (s+1) δ w) (hw : ∀ t, Differentiable ℝ (w t)) (i : Fin 3) :
    Variation.VC s δ (fun t x => fderiv ℝ (w t) x (Pi.single i (1:ℝ))) := by
  intro L
  obtain ⟨B,E,hB,hE,bd,diff,eq⟩ := scalar_source (show 4 ≤ s+1 by omega) (h L)
  let a := fun t => sourceCoeff (fun x => L (w t x))
  have de (t x) : synth (derivativeSpectrum i (a t)) x =
      (L (fderiv ℝ (w t) x (Pi.single i (1:ℝ))) : ℂ) := by
    have q := derivativeSpectrum_synth i (bd t) hs x
    simp_rw [eq t] at q
    have hd : HasDerivAt (line x i) (Pi.single i (1:ℝ)) 0 := by
      have ex : line x i = fun t : ℝ => x + t • Pi.single i (1:ℝ) := by
        funext t j
        simp [line,Pi.single_apply]
      rw [ex]
      simpa only [one_smul] using
        ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add x
    have H := L.toContinuousLinearMap.hasFDerivAt.comp x (hw t x).hasFDerivAt
    have he : x = line x i 0 := by ext; simp [line]
    exact q.unique (H.comp_hasDerivAt_of_eq 0 hd he).ofReal_comp
  refine Controlled.of_twin hB hE fun t r => ⟨_,_,de t,de r,
    derivativeSpectrum_cap i (bd t),derivativeSpectrum_cap i (bd r),?_⟩
  have he : derivativeSpectrum i (a t) - derivativeSpectrum i (a r) =
      derivativeSpectrum i (a t - a r) := by
    funext d
    simp only [derivativeSpectrum,Pi.sub_apply,mul_sub]
  rw [he]
  exact derivativeSpectrum_cap i (diff t r)

#print axioms derivativeSpectrum_cap
#print axioms derivativeSpectrum_synth
#print axioms controlled_derivative
end EMKG.Uniform.Torus.Family
