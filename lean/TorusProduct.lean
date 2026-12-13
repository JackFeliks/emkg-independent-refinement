import Torus

/-! Multiplication by a continuous, absolutely convergent Fourier series
on the torus. The input field only has to belong to L². -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {a : Freq → ℂ} {u v : Ambient ℂ}

private theorem coeff_product (h : Summable (fun n => ‖a n‖)) (u : Ambient ℂ) (n : Freq) :
    HasSum (fun j => a (n-j)*u j)
      (mFourierCoeff (fun x => kernel a x*synthesis u x) n) := by
  let f := synthesis u
  let F : Freq → Point → ℂ := fun d x => a d * (mFourier (-(n-d)) x * f x)
  let g : Point → ℂ := fun x => mFourier (-n) x * (kernel a x * f x)
  have ih : HasSum (fun d => ∫ x, F d x ∂μ) (∫ x, g x ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (fun d x => ‖a d‖ * ‖f x‖) ?_ ?_ ?_ ?_ ?_
    · exact fun d => ((mFourier (-(n-d))).continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)).const_mul _
    · refine fun d => Filter.Eventually.of_forall fun x => ?_
      have hb : ‖mFourier (-(n-d)) x‖ ≤ 1 :=
        ((mFourier (-(n-d))).norm_coe_le_norm x).trans_eq mFourier_norm
      simp only [F,norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb) (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun x => h.mul_right _
    · simp_rw [tsum_mul_right]
      exact ((Lp.memLp f).integrable (by norm_num)).norm.const_mul _
    · refine Filter.Eventually.of_forall fun x => ?_
      refine (((kernel_apply h x).mul_right (f x)).mul_left (mFourier (-n) x)).congr_fun fun d => ?_
      unfold F
      rw [show -(n-d) = -n+d by abel,mFourier_add]
      ring
  have sm : HasSum (fun d => a d * u (n-d))
      (mFourierCoeff (fun x => kernel a x*synthesis u x) n) := by
    refine ih.congr_fun fun d => ?_
    rw [← coefficient u (n-d)]
    unfold F
    rw [integral_const_mul]
    rfl
  have eq : (fun j => a (n-j)*u j) = (fun d => a d*u (n-d)) ∘ Equiv.subLeft n := by
    funext j
    change _ = a (n-j)*u (n-(n-j))
    rw [sub_sub_cancel]
  rw [eq]
  exact (Equiv.subLeft n).hasSum_iff.mpr sm

theorem scalar_action (h : Summable (fun n => ‖a n‖))
    (hv : ∀ n, HasSum (fun j => a (n-j)*u j) (v n)) :
    ⇑(synthesis v) =ᵐ[μ] fun x => kernel a x * synthesis u x := by
  have top : MemLp (kernel a) ⊤ μ :=
    memLp_top_of_bound (kernel a).continuous.aestronglyMeasurable ‖kernel a‖
      (Filter.Eventually.of_forall (kernel a).norm_coe_le_norm)
  have hm : MemLp (fun x => kernel a x * synthesis u x) 2 μ :=
    (Lp.memLp (synthesis u)).mul' top
  let w := hm.toLp _
  have hw : ⇑w =ᵐ[μ] fun x => kernel a x * synthesis u x := hm.coeFn_toLp
  have eq : v = synthesis.symm w := by
    apply lp.ext
    funext n
    refine ((hv n).unique (coeff_product h u n)).trans ?_
    refine Eq.trans ?_ (mFourierBasis_repr w n).symm
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [hx]
  rw [eq,synthesis.apply_symm_apply]
  exact hw

def leftMul (c : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c

theorem scalar_convolution (h : Summable (fun n => ‖a n‖)) :
    ∃ T : Ambient ℂ →L[ℝ] Ambient ℂ, ‖T‖ ≤ ∑' n, ‖a n‖ ∧
      (∀ u n, HasSum (fun j => a (n-j)*u j) (T u n)) ∧
      ∀ u, ⇑(synthesis (T u)) =ᵐ[μ] fun x => kernel a x * synthesis u x := by
  have le (n : Freq) : ‖leftMul (a n)‖ ≤ ‖a n‖ :=
    ((ContinuousLinearMap.mul ℝ ℂ).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le _ _))
  have hs : Summable (fun n => ‖leftMul (a n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le h
  obtain ⟨T,bt,st⟩ := convolution (fun n => leftMul (a n)) hs
  exact ⟨T,bt.trans (hs.tsum_le_tsum le h),st,fun u => scalar_action h (st u)⟩

#print axioms scalar_action
#print axioms scalar_convolution

end EMKG.Uniform.Torus
