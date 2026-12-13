import DirectLimit

/-! Average the ordinary magnetic curl before differentiating in the
signed length. The integral identity includes zero and negative lengths. -/
noncomputable section
namespace EMKG.Full.Length
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem edge_partial {f : SpaceTime → ℝ} (hf : ContDiff ℝ ∞ f)
    (w z v : SpaceTime) (s : ℝ) :
    fderiv ℝ (edgeAverage f w) (s,z) (0,v) =
      ∫ t in (0:ℝ)..1, fderiv ℝ f (z + (t*s) • w) v := by
  have h := edge_velocity hf w z v s 0 s (Or.inl rfl)
  rw [zero_smul,add_zero,centeredAverage_eq,add_sub_cancel_right] at h
  have hd : HasDerivAt (fun a : ℝ => (s,z + a • v)) (0,v) 0 :=
    (hasDerivAt_const _ _).prodMk (by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hd' := ((edgeAverage_smooth hf w).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) hd
  have eq := hd'.unique h
  simpa only [zero_smul,add_zero,edgeAverage] using eq

theorem link_difference {f : SpaceTime → ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (z : SpaceTime) (i j : Axis) :
    signedQuotient (edgeAverage f (direction j)) (0,direction i) (s,s,z) =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        fderiv ℝ f (z + (u*s) • direction i + (v*s) • direction j) (direction i) := by
  unfold signedQuotient
  apply intervalIntegral.integral_congr
  intro u _
  simp only [← mul_smul,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
  exact edge_partial hf _ _ _ _

private theorem area_sub (a b : ℝ → ℝ → ℝ)
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, a u v) -
      (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, b v u) =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (a u v - b v u) := by
  have swap : (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, b v u) =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, b v u := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_integral_swap (f:=b)
    rw [Measure.prod_restrict]
    exact (hb.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hc : Continuous (Function.uncurry (fun u v => b v u)) := hb.comp continuous_swap
  have left := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) ha 0 1
  have right := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hc 0 1
  rw [swap,← intervalIntegral.integral_sub (left.intervalIntegrable _ _)
    (right.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  exact (intervalIntegral.integral_sub ((ha.uncurry_left u).intervalIntegrable _ _)
    ((hc.uncurry_left u).intervalIntegrable _ _)).symm

theorem area_curl (f : Fields) (hf : RegularFields f) (s : ℝ) (z : SpaceTime) (i j : Axis) :
    (oProfile f (s,z)).2.2.2.2 i j =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        (fderiv ℝ (f.A j) (z + (u*s) • direction i + (v*s) • direction j) (direction i) -
         fderiv ℝ (f.A i) (z + (u*s) • direction i + (v*s) • direction j) (direction j)) := by
  let a (i j : Axis) (u v : ℝ) :=
    fderiv ℝ (f.A j) (z + (u*s) • direction i + (v*s) • direction j) (direction i)
  have hc (i j : Axis) : Continuous (Function.uncurry (a i j)) := by
    have hd := (contDiff_infty_iff_fderiv.mp (hf.A j)).2.continuous
    unfold Function.uncurry a
    fun_prop
  change signedQuotient (edgeAverage (f.A j) (direction j)) (0,direction i) (s,s,z)
      - signedQuotient (edgeAverage (f.A i) (direction i)) (0,direction j) (s,s,z) = _
  rw [link_difference (hf.A j),link_difference (hf.A i),area_sub (a i j) (a j i) (hc i j) (hc j i)]
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only [a]
  rw [add_right_comm z ((v*s) • direction j)]

#print axioms edge_partial
#print axioms link_difference
#print axioms area_curl
end EMKG.Full.Length
