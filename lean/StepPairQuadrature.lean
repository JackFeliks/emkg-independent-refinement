import StepPairOsc

/-! Second-order quadrature for arbitrary translations of a smooth periodic
integrand. The same constant works for every offset and time on a compact slab. -/
noncomputable section
namespace EMKG.Full.Algebra
open Set Filter Relative
open scoped NNReal ContDiff Topology Real
open Finset Physical
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
open Geometry.Charged.Jets
open MeasureTheory
namespace PairRule
variable {F : SpaceTime → ℝ} {τ : ℝ}

theorem cube_volume : volume.real cube = (2 * π)^3 := by
  rw [Measure.real_def,cube,Real.volume_Icc_pi]
  simp only [Pi.zero_apply,sub_zero,prod_const,card_univ,Fintype.card_fin,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]

theorem sum_continuous (hf : ContDiff ℝ ∞ F) (n : ℕ) (t : ℝ) :
    Continuous (fun x : Spatial => nodeSum F n t (0,x)) :=
  continuous_finsetSum _ fun _ _ =>
    hf.continuous.comp (continuous_const.add (continuous_const.prodMk continuous_id))

theorem sum_integral (hf : ContDiff ℝ ∞ F) (pf : FieldPeriodic F) (n : ℕ) (t : ℝ) :
    (∫ y in cube, nodeSum F n t (0,y)) =
      (Fintype.card (Grid n) : ℝ) * spatialIntegral F t := by
  let G (x : Grid n) (y : Spatial) := F ((t,location n x)+(0,y))
  have J (x : Grid n) : IntegrableOn (G x) cube := by
    have H : Continuous (G x) :=
      hf.continuous.comp (continuous_const.add (continuous_const.prodMk continuous_id))
    exact H.continuousOn.integrableOn_compact isCompact_Icc
  have K (x : Grid n) : (∫ y in cube, G x y) = spatialIntegral F t := by
    refine Eq.trans ?_ (shift hf pf t (location n x))
    unfold spatialIntegral G
    simp only [Prod.mk_add_mk,add_comm (location n x)]
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  exact (integral_finsetSum univ (f:=G) (fun x _ => J x)).trans (sum_congr rfl fun x _ => K x)

theorem shifted_rule (hf : ContDiff ℝ ∞ F) (pf : FieldPeriodic F) (τ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 τ → ∀ v : SpaceTime, v.1 = 0 →
      |spacing n ^ 3 * nodeSum F n t v - spatialIntegral F t| ≤ B*spacing n^2 := by
  obtain ⟨C,c,P⟩ := translate_sum hf pf τ
  refine ⟨2*C*(2*π)^3,by positivity,?_⟩
  intro n t ht v hv
  obtain ⟨r,a⟩ := v
  change r = 0 at hv
  subst r
  let N := (Fintype.card (Grid n) : ℝ)
  let A := N*C*spacing n^2
  let f := fun y : Spatial => nodeSum F n t (0,y)
  have bd (y : Spatial) (_ : y ∈ cube) : ‖f y - f a‖ ≤ 2*A := by
    rw [Real.norm_eq_abs]
    have D := P n t ht y
    have E := P n t ht a
    unfold f A N
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp D,abs_le.mp E])
  have K : IsCompact cube := isCompact_Icc
  have H := norm_setIntegral_le_of_norm_le_const (μ:=volume) K.measure_lt_top bd
  have Hf : IntegrableOn f cube := (sum_continuous hf n t).continuousOn.integrableOn_compact K
  have Hc : IntegrableOn (fun _ : Spatial => f a) cube :=
    continuousOn_const.integrableOn_compact K
  rw [integral_sub Hf Hc,setIntegral_const,smul_eq_mul,cube_volume,
    sum_integral hf pf,Real.norm_eq_abs] at H
  have hn : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ hn
  rw [abs_sub_comm,show N * |spatialIntegral F t - spacing n ^ 3 * nodeSum F n t (0,a)| =
    |N*(spatialIntegral F t - spacing n ^ 3 * nodeSum F n t (0,a))| by rw [abs_mul,abs_of_pos hn],
    mul_sub,← mul_assoc]
  change |N * spatialIntegral F t - N*spacing n ^ 3 * f a| ≤ _
  rw [show N*spacing n ^ 3 = (2*π)^3 from grid_volume n]
  refine H.trans_eq ?_
  unfold A
  ring

#print axioms shifted_rule
end PairRule
end EMKG.Full.Algebra
