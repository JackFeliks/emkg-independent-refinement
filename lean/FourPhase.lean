import UCBase
noncomputable section
namespace EMKG.Full.Length
open EMKG.Uniform EMKG.Uniform.Torus Series PositiveStep CoupledSymbol
open scoped ContDiff
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 24576

private def exponent (d : Freq) : Spatial →L[ℝ] ℂ :=
  bounded {
    toFun := fun x => (argument d x : ℂ) * Complex.I
    map_add' := by
      intro x y
      simp only [argument,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,add_mul]
    map_smul' := by
      intro c x
      have h : argument d (c • x) = c * argument d x := by
        unfold argument
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
      rw [h,Complex.ofReal_mul,mul_assoc,RingHom.id_apply,Complex.real_smul] }

private theorem exponent_bound (d : Freq) : ‖exponent d‖ ≤ 3*(1+‖d‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖(argument d x : ℂ) * Complex.I‖ ≤ _
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h := argument_bound d x 0
  rw [show argument d 0 = 0 by simp [argument],sub_zero,sub_zero] at h
  exact h.trans_eq (by ring)

theorem wave_smooth (d : Freq) (c : ℂ) :
    ContDiff ℝ ∞ (fun x : Spatial => phase x d * c) :=
  (exponent d).contDiff.cexp.mul contDiff_const

theorem wave_bound (d : Freq) (c : ℂ) (j : ℕ) (x : Spatial) :
    ‖iteratedFDeriv ℝ j (fun y : Spatial => phase y d * c) x‖ ≤
      (3*(1+‖d‖))^j * ‖c‖ := by
  induction j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,pow_zero]
  | succ j ih =>
    let L : ℂ →L[ℝ] (Spatial →L[ℝ] ℂ) :=
      (ContinuousLinearMap.toSpanSingleton ℂ (exponent d)).restrictScalars ℝ
    have eq : fderiv ℝ (fun y : Spatial => phase y d * c) =
        L ∘ (fun y : Spatial => phase y d * c) := by
      funext y
      have h : HasFDerivAt (fun z : Spatial => phase z d * c)
          (c • (phase y d • exponent d)) y :=
        (exponent d).hasFDerivAt.cexp.mul_const c
      rw [h.fderiv,smul_smul,mul_comm]
      rfl
    have hL : ‖L‖ ≤ 3*(1+‖d‖) := by
      unfold L
      rw [ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton]
      exact exponent_bound d
    rw [← norm_iteratedFDeriv_fderiv,eq,pow_succ',mul_assoc]
    refine (L.norm_iteratedFDeriv_comp_left (contDiff_infty.mp (wave_smooth d c) j).contDiffAt le_rfl).trans ?_
    exact mul_le_mul hL ih (norm_nonneg _) (by positivity)

#print axioms wave_smooth
#print axioms wave_bound
end EMKG.Full.Length
