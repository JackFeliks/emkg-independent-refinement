import RateBounds

/-! Uniform order of the primary momentum monitor and smoothness of the
integrated evolution residual paired against a frozen spatial test. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Set Filter ConstraintContact
open scoped ContDiff Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

theorem monitor_order {f : Fields} {n : ℕ} (hf : RegularFields f) (P : PrimaryFlat f n) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), monitor f t ≤ K*t^(2*n) := by
  obtain ⟨A,a,L⟩ := scalar_flat_bound (πN_smooth hf) 1 P.1
  choose B b S using fun i => scalar_flat_bound (πB_smooth hf i) 1 (P.2 i)
  let C := A + ∑ i, B i
  have H : A ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => b i)
  have J (i : Axis) : B i ≤ C :=
    (Finset.single_le_sum (f:=B) (fun j _ => b j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left a)
  refine ⟨4*C^2*spatialIntegral (fun _ => 1) 0,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have h : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  exact (monitor_power (n:=n) (C:=C) hf (fun x hx =>
    ⟨(L t h x hx).trans (mul_le_mul_of_nonneg_right H (pow_nonneg h.1 n)),
     fun i => (S i t h x hx).trans (mul_le_mul_of_nonneg_right (J i) (pow_nonneg h.1 n))⟩)).2

theorem gap_smooth {u s : Scalar} (S : Test s) (U : Test u) :
    ContDiff ℝ ∞ (spatialIntegral (fun z => freezeTest s z * u z)) := by
  have H : ContDiff ℝ ∞ (fun z => freezeTest s z * u z) := ((frozen_test S).mul U).left
  have F (k : ℕ) :
      Differentiable ℝ (iteratedDeriv k (spatialIntegral (fun z => freezeTest s z * u z))) := by
    rw [spatialIntegral_iterated H]
    exact fun t => (spatialIntegral_time (smooth_D H k) t).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun k _ => (F k).continuous,fun k _ => F k⟩

#print axioms monitor_order
#print axioms gap_smooth
end EMKG.Full.Geometry.Charged.Jets.ADM
