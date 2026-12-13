import CanonicalLaw
import DerivativeFlow

/-! Uniform, arbitrarily high pointwise Fourier decay of smooth periodic
fields on compact time slabs. One differentiation in a maximizing spatial
coordinate gains one power of the frequency norm. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory Full Full.CoupledSymbol Full.GravityEquation
  Full.PositiveStep Physical
open TimeRef
open Series
open scoped ContDiff Real
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α : Type} [Fintype α]

private theorem scalar_wrap (f : SpaceTime → ℝ) (pf : FieldPeriodic f) (t : ℝ) :
    ∀ x y, wrap x = wrap y → f (t,x) = f (t,y) := by
  intro x y he
  apply pf t x y
  intro j
  have hz : (((x j / (2*π) - y j / (2*π) : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun he j)
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  rw [zsmul_eq_mul,mul_one,← sub_div] at hk
  exact ⟨k,by linarith [(div_eq_iff (show (2:ℝ)*π ≠ 0 by positivity)).mp hk.symm]⟩

private theorem scalar_step (f : SpaceTime → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : FieldPeriodic f) (t : ℝ) (d : Freq) (i : Fin 3) :
    ‖sourceCoeff (fun x => fderiv ℝ f (t,x) (direction i)) d‖ =
      ‖d i‖ * ‖sourceCoeff (fun x => f (t,x)) d‖ := by
  have h : ContDiff ℝ ∞ (fun x : Spatial => f (t,x)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have he (x : Spatial) : fderiv ℝ f (t,x) (direction i) =
      fderiv ℝ (fun y => f (t,y)) x (Pi.single i (1:ℝ)) :=
    (slice_direction f hf t (t,x) i).symm.trans
      (spatialD_freeze (fun y => f (t,y)) (h.differentiable (by simp)) (t,x) i)
  simp_rw [he,sourceCoeff_derivative _ h (scalar_wrap f pf t),norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Int.norm_cast_real]

theorem slab_fourier_point (s : ℕ) (T : ℝ) (f : SpaceTime → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : FieldPeriodic f) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc 0 T, ∀ d : Freq,
      wt s d * ‖sourceCoeff (fun x => f (t,x)) d‖ ≤ A := by
  induction s generalizing f with
  | zero =>
    have hc : IsCompact ((Set.Icc (0:ℝ) T) ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max 0 B,le_max_left _ _,fun t ht d => ?_⟩
    rw [wt,pow_zero,one_mul,sourceCoeff_integral]
    refine le_trans (norm_integral_le_of_norm_le_const (C:=B) ?_) ?_
    · filter_upwards with x
      rw [norm_mul,norm_character,one_mul,Complex.norm_real]
      exact hB (t,unwrap x) ⟨ht,unwrap_mem x⟩
    simp
  | succ s ih =>
    obtain ⟨B,b,h⟩ := ih f hf pf
    choose C c g using fun i : Fin 3 =>
      ih (fun z => fderiv ℝ f z (direction i))
        ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)
        (field_derivative_periodic hf pf _)
    refine ⟨B + ∑ i, C i, add_nonneg b (Finset.sum_nonneg fun i _ => c i),fun t ht d => ?_⟩
    obtain ⟨i,hi,top⟩ := Finset.univ.exists_max_image (fun j => ‖d j‖) Finset.univ_nonempty
    have eq : ‖d‖ = ‖d i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => top j (Finset.mem_univ _))
      (norm_le_pi_norm d i)
    have lim := (g i t ht d).trans (Finset.single_le_sum (fun j _ => c j) hi)
    rw [scalar_step f hf pf t d i,← eq] at lim
    rw [show wt (s+1) d = wt s d * (1+‖d‖) by simp [wt,pow_succ],mul_assoc,add_mul,
      one_mul,mul_add]
    exact add_le_add (h t ht d) lim

#print axioms slab_fourier_point
end EMKG.Uniform.Torus.Family
