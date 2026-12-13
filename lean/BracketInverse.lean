import BracketWindow
noncomputable section
namespace EMKG.Full.Algebra
open Finset Filter Set Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped RealInnerProductSpace ContDiff Topology Real
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 24576
variable {G : Type} [Fintype G] {T : Shifts G} {h : ℝ}

theorem observation_window (v : Phase G) (x : G) (hp : 0 < h) (hs : h ≤ 1) :
    ‖J T h x v‖ ≤ 4 * √(window T v x) / h := by
  let R := √(window T v x)
  have hc : 0 ≤ R := Real.sqrt_nonneg _
  have K : R ≤ 4 * R / h := (le_div_iff₀ hp).mpr (by nlinarith)
  have P (a : Hop) := local_coordinates (T:=T) v x a none
  have B (i : Axis) : ‖v.1.1 (T i x)‖ ≤ R := (P (some (i,true))).1
  have C (i : Axis) : ‖v.1.1 ((T i).symm x)‖ ≤ R := (P (some (i,false))).1
  have A : ‖v.1.1 x‖ ≤ R := (P none).1
  change ‖((0:ℝ), observeG T h x v.1,MatterLift.extract T h x v.2)‖ ≤ 4*R/h
  refine norm_prod_le_iff.mpr ⟨by rw [norm_zero]; positivity,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · refine norm_prod_le_iff.mpr ⟨A.trans K,norm_prod_le_iff.mpr ⟨(P none).2.1.trans K,
      norm_prod_le_iff.mpr ⟨?_,?_⟩⟩⟩
    · apply (pi_norm_le_iff_of_nonempty _).mpr
      intro i
      change ‖(2*h)⁻¹ • (v.1.1 (T i x) - v.1.1 ((T i).symm x))‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0 < 2*h),
        inv_mul_eq_div]
      calc
        _ ≤ (R+R)/(2*h) := div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (B i) (C i))) (by positivity)
        _ ≤ _ := by field_simp; linarith
    · apply (pi_norm_le_iff_of_nonempty _).mpr
      intro i
      change ‖(2*h)⁻¹ • (v.1.1 (T i x) + v.1.1 ((T i).symm x) - (2:ℝ) • v.1.1 x)‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0 < 2*h),
        inv_mul_eq_div]
      have W : ‖(2:ℝ) • v.1.1 x‖ ≤ 2*R := by simpa [norm_smul] using (mul_le_mul_of_nonneg_left A (by norm_num : (0:ℝ) ≤ 2))
      calc
        _ ≤ (R+R+2*R)/(2*h) := div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (B i) (C i))) W)) (by positivity)
        _ ≤ _ := by field_simp; linarith
  · exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr
      ⟨(P none).2.2.2.1.trans K,(P none).2.2.2.2.2.trans K⟩,norm_prod_le_iff.mpr
        ⟨signed_window v x true hp hs,signed_window v x false hp hs⟩⟩

theorem inverse_observation (v : Phase G) (hp : 0 < h) (hs : h ≤ 1) :
    h^2 * defectSq T h v ≤ 784 * raw v := by
  have b (x : G) : h^2 * ‖J T h x v‖^2 ≤ 16 * window T v x := by
    have H := (le_div_iff₀ hp).mp (observation_window (T:=T) v x hp hs)
    have D := pow_le_pow_left₀ (by positivity) H 2
    have K : 0 ≤ window T v x := sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow,mul_pow,Real.sq_sqrt K] at D
    linarith
  unfold defectSq mass
  rw [mul_sum]
  exact (sum_le_sum (s:=univ) (fun x _ => b x)).trans (by rw [← mul_sum,window_sum]; exact le_of_eq (by ring))

#print axioms inverse_observation
end EMKG.Full.Algebra
