import RegCenterSlope

/-! Second-order spatial derivative recovery at the actual nodes by
orientation-corrected centering. The observation changes, the EMKG
evolution does not. -/
noncomputable section
namespace EMKG.Full.Selector
open Set PositiveStep Relative
open scoped Real ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

namespace Slope
private theorem average_square {a b c d : ℝ} (ha : 0 ≤ a)
    (h : a ≤ (b+c)/2 + d) : a^2 ≤ b^2 + c^2 + 2*d^2 := by
  refine (pow_le_pow_left₀ ha h 2).trans ?_
  nlinarith only [sq_nonneg (b-c),sq_nonneg (b+c-2*d)]

theorem symmetric_rms {I : Type} [Fintype I] [Nonempty I] {A D : ℝ}
    (σ : Equiv.Perm I) (a b : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hd : 0 ≤ D)
    (near : ∀ i, a i ≤ (b i + b (σ i))/2 + D)
    (hb : Real.sqrt ((∑ i, b i^2) / (Fintype.card I:ℝ)) ≤ A) :
    Real.sqrt ((∑ i, a i^2) / (Fintype.card I:ℝ)) ≤ 2*(A+D) := by
  have hm : 0 < (Fintype.card I:ℝ) := by positivity
  rw [Real.sqrt_le_iff,div_le_iff₀ hm] at hb ⊢
  obtain ⟨hA,sq⟩ := hb
  refine ⟨by positivity,?_⟩
  have one (i : I) := average_square (ha i) (near i)
  refine (Finset.sum_le_sum (fun i _ => one i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Equiv.sum_comp σ (fun i => b i^2)]
  have alg : A^2 + A^2 + 2*D^2 ≤ (2*(A+D))^2 := by
    nlinarith only [sq_nonneg A,sq_nonneg D,mul_nonneg hA hd]
  linarith only [sq,mul_le_mul_of_nonneg_right alg hm.le]

end Slope

theorem centered_physical_slope (T : ℝ) (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} {R P k t : ℝ} {x : Phase (Grid n)},
      t ∈ Icc 0 T → SampleSlope n R P k x (samplePhase f n t) → ∀ i,
      Real.sqrt ((∑ j, ‖centeredSlope n x i j - continuumSlope f t i (location n j)‖^2) /
        (Fintype.card (Grid n):ℝ)) ≤ 2*(R*(spacing n)^2 + P*(spacing n^2+k^2) + D*spacing n^2) := by
  obtain ⟨D,hD,center⟩ := Slope.sample_center T f hf pf
  refine ⟨D,hD,?_⟩
  intro n R P k t x ht h i
  let v := samplePhase f n t
  refine Slope.symmetric_rms (moves n i).symm _
    (fun j => ‖jetSlope n x i j - jetSlope n v i j‖)
    (fun _ => norm_nonneg _) (by positivity) ?_ (h i).1
  intro j
  refine (norm_sub_le_norm_sub_add_norm_sub _ (centeredSlope n v i j) _).trans ?_
  exact add_le_add Slope.centered_norm (center ht i j)

theorem continuumSlope_spatialD (f : Fields) (hf : RegularFields f) (t : ℝ)
    (i : Axis) (y : Spatial) :
    continuumSlope f t i y = spatialD (continuumObservation f) (t,y) i := by
  let L : SpaceTime →L[ℝ] ProfilePoint := (ContinuousLinearMap.fst ℝ ℝ Spatial).prod
    ((0 : SpaceTime →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Spatial))
  have eq : fullProfile f ∘ L = continuumObservation f :=
    funext fun p => fullProfile_zero f hf p.1 p.2
  have der := (((fullProfile_smooth f hf).differentiable (by simp) _).hasFDerivAt.comp
    (t,y) L.hasFDerivAt).fderiv
  rw [eq] at der
  exact congrArg (fun l : SpaceTime →L[ℝ] Jet => l (direction i)) der.symm

#print axioms continuumSlope_spatialD
#print axioms centered_physical_slope
end EMKG.Full.Selector
