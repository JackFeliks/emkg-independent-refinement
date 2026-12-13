import ResidualProjected

/-! The double taper preserves the center of the metric expansion.
For each scalar observation, compute the Fourier coefficients of its
real finite synthesis, including its constant part. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection Full Full.CoupledSymbol Series TimeRef
open scoped ContDiff
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α] {s n : ℕ}

theorem coeff_constant (c : ℝ) (d : Freq) :
    sourceCoeff (fun _ => c) d = c * delta ℂ d := by
  have one : sourceCoeff (fun _ => 1) = delta ℂ := by
    refine sourceCoeff_eq (s:=4) le_rfl (delta_cap (R:=ℂ) 4) ?_
    intro x
    unfold synth
    rw [tsum_eq_single (0 : Freq) (fun i hi => by simp [delta,hi])]
    simp [phase,PositiveStep.argument,delta]
  simpa only [mul_one,one] using sourceCoeff_mul c (fun _ => 1) d

theorem coeff_truncate (hn : 0 < (n:ℝ)) (f : Spatial → ℝ) (d : Freq) :
    sourceCoeff (truncateReal n (fun p => taper n p ^ 2) f) d =
      ((taper n d ^ 2:ℝ):ℂ) * sourceCoeff f d := by
  let a := fun p : Freq => ((taper n p ^ 2:ℝ):ℂ) * sourceCoeff f p
  have away (p : Freq) (hp : p ∉ Set.range (mode n)) : a p = 0 := by
    simp [a,outside hn p hp]
  have summ : Summable (fun p => ‖a p‖) := by
    apply summable_of_ne_finset_zero (s:=Finset.univ.image (mode n))
    intro p hp
    have hh : p ∉ Set.range (mode n) := by
      rintro ⟨j,rfl⟩
      exact hp (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact (congrArg norm (away p hh)).trans norm_zero
  have eq (x : Spatial) : synth a x = (truncateReal n (fun p => taper n p ^ 2) f x : ℂ) := by
    unfold synth truncateReal
    rw [← (mode_inj n).tsum_eq,tsum_fintype]
    · simp only [smul_eq_mul,a]
      apply Complex.ext
      · simp
      · rw [Complex.ofReal_im]
        exact truncateReal_im n (fun p => taper n p ^ 2) (by intro p; simp [taper]) f x
    intro p hp
    by_contra hn'
    apply hp
    simp only [away p hn',smul_zero]
  have ident : (fun x : Point => (truncateReal n (fun p => taper n p ^ 2) f (unwrap x) : ℂ)) =
      ⇑(kernel a) := funext fun x => ((kernel_unwrap summ x).trans (eq _)).symm
  rw [sourceCoeff,ident,kernel_coeff summ]

theorem coeff_center (hn : 0 < (n:ℝ)) (f : Spatial → ℝ) (hf : Continuous f)
    (c : ℝ) (d : Freq) :
    sourceCoeff (fun x => truncateReal n (fun p => taper n p ^ 2) f x - c) d =
      ((taper n d ^ 2:ℝ):ℂ) * sourceCoeff (fun x => f x - c) d := by
  rw [sourceCoeff_sub (truncateReal_smooth _ _ _).continuous continuous_const,
    sourceCoeff_sub hf continuous_const,coeff_truncate hn,coeff_constant]
  by_cases hd : d = 0
  · subst d
    rw [taper_low hn 0 (by simp)]
    simp
  simp [delta,hd]

#print axioms coeff_constant
#print axioms coeff_truncate
#print axioms coeff_center
end EMKG.Uniform.Torus.Family
