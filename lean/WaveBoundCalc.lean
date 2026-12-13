import WaveRegular

/-! Compact uniform bounds for the lower-order expressions, and Cauchy data for the primary momenta. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open Set Filter
open scoped Real Topology Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {T : ℝ} {f : Fields}


private theorem part_sq (f : Fields) (a : Option Axis) (z : SpaceTime) :
    (prim f a z)^2 + (adv f (prim f a) z)^2 + (∑ i, (dx (prim f a) i z)^2) ≤ sizeSq f z := by
  unfold sizeSq
  exact Finset.single_le_sum (f:=fun a => (prim f a z)^2 + (adv f (prim f a) z)^2 +
    (∑ i, (dx (prim f a) i z)^2)) (fun _ _ => by positivity) (Finset.mem_univ _)

private theorem tot_sq (f : Fields) (z : SpaceTime) : 0 ≤ sizeSq f z := by
  unfold sizeSq
  positivity

theorem Lower.bound {u : Scalar} (L : Lower f u) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc 0 T ×ˢ cube, (u z)^2 ≤ C * sizeSq f z := by
  induction L with
  | zero =>
    exact ⟨0,le_rfl,fun _ _ => by simp⟩
  | val a =>
    refine ⟨1,zero_le_one,fun z _ => ?_⟩
    rw [one_mul]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (part_sq f a z))
  | speed a =>
    refine ⟨1,zero_le_one,fun z _ => ?_⟩
    rw [one_mul]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (part_sq f a z))
  | space a i =>
    refine ⟨1,zero_le_one,fun z _ => ?_⟩
    rw [one_mul]
    exact (Finset.single_le_sum (f:=fun j => (dx (prim f a) j z)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (part_sq f a z))
  | @add u v _ _ U V =>
    obtain ⟨a,ha,A⟩ := U
    obtain ⟨b,hb,B⟩ := V
    refine ⟨2*(a+b),by positivity,fun z hz => ?_⟩
    nlinarith only [A z hz, B z hz, sq_nonneg (u z - v z)]
  | @mul c u hc _ U =>
    obtain ⟨a,ha,A⟩ := U
    have K : IsCompact (Icc 0 T ×ˢ cube) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨b,B⟩ := K.exists_bound_of_continuousOn hc.continuous.continuousOn
    refine ⟨b^2 * a,by positivity,fun z hz => ?_⟩
    have E : (c z)^2 ≤ b^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using B z hz) _
    rw [mul_pow,mul_assoc]
    exact mul_le_mul E (A z hz) (sq_nonneg _) (sq_nonneg _)

theorem wave_bound (_ht : 0 < T) (_hf : RegularFields f) (W : WaveSystem f T) :
    WaveBound f T := by
  choose r h g using W
  choose C hC B using fun a => (h a).bound T
  refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ => hC a,?_⟩
  intro t ht x hx a
  rw [g a t ht x]
  exact (B a (t,x) ⟨ht,hx⟩).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=C)
      (fun b _ => hC b) (Finset.mem_univ a)) (tot_sq _ _))

theorem wave_init (hf : RegularFields f) (P : ∀ n, PrimaryFlat f n) :
    ∀ a, ∀ x : Spatial, prim f a (0,x)=0 ∧ adv f (prim f a) (0,x)=0 := by
  intro a x
  have U : ContDiff ℝ ∞ (prim f a) := by
    cases a with
    | none => exact πN_smooth hf
    | some i => exact πB_smooth hf i
  have H : Flat 2 (prim f a) := by
    cases a with
    | none => exact (P 2).1
    | some i => exact (P 2).2 i
  have Z (y : Spatial) : prim f a (0,y) = 0 := H 0 (by decide) y
  have V : dt (prim f a) (0,x) = 0 := H 1 (by decide) x
  have X (i : Axis) : dx (prim f a) i (0,x) = 0 := by
    rw [dx,spatial_trace U (hg:=contDiff_const (c:=(0:ℝ))) Z]
    simp [spatialD]
  refine ⟨Z x,?_⟩
  simp only [adv,V,X,mul_zero,Finset.sum_const_zero,sub_zero]

#print axioms wave_bound
#print axioms wave_init
end EMKG.Full.Geometry.Charged.Jets.ADM
