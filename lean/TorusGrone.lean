import TorusBase

/-! Scalar energy bounds on arbitrary two-sided partial intervals.
The startup estimate only needs derivative control below the barrier. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Torus
open Set Filter Metric
open scoped ContDiff Topology NNReal Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 24576
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {Ω : Set E} {H : E → E → E → ℝ} {A : E → Axis → E → E} {g : E → E}


private theorem grow_right {B C r b : ℝ} {Y : ℝ → ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hb : b ∈ Icc 0 r) (I : Y 0 ≤ B)
    (D : ∀ t ∈ Icc 0 b, ∃ d : ℝ, HasDerivAt Y d t ∧ |d| ≤ C * Y t) :
    ∀ t ∈ Icc 0 b, Y t ≤ B * Real.exp (C*r) := by
  let Z := fun t => Real.exp (-C*t) * Y t
  have K (t : ℝ) (ht : t ∈ Icc 0 b) : DifferentiableAt ℝ Z t ∧ deriv Z t ≤ 0 := by
    obtain ⟨d,h,hd⟩ := D t ht
    have H : HasDerivAt Z (Real.exp (-C*t) * (d - C*Y t)) t := by
      apply ((((hasDerivAt_id' t).const_mul (-C)).exp).fun_mul h).congr_deriv
      ring
    rw [H.deriv]
    exact ⟨H.differentiableAt,mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr ((le_abs_self d).trans hd))⟩
  have M : AntitoneOn Z (Icc 0 b) := antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
    (fun t h => (K t h).1.continuousAt.continuousWithinAt)
    (fun t h => (K t (interior_subset h)).1.differentiableWithinAt)
    (fun t h => (K t (interior_subset h)).2)
  intro t ht
  have Q : Z t ≤ Z 0 := M ⟨le_rfl,hb.1⟩ ht ht.1
  simp only [Z,mul_zero,Real.exp_zero,inv_one,one_mul,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀' (Real.exp_pos _)] at Q
  exact Q.trans (mul_le_mul I (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht.2.trans hb.2) hC)) (Real.exp_pos _).le hB.le)

private theorem reflect_rate {Y : ℝ → ℝ} {C t : ℝ}
    (H : ∃ d : ℝ, HasDerivAt Y d (-t) ∧ |d| ≤ C * Y (-t)) :
    ∃ d : ℝ, HasDerivAt (fun s => Y (-s)) d t ∧ |d| ≤ C * Y (-t) := by
  obtain ⟨d,h,b⟩ := H
  exact ⟨-d,by simpa using! h.comp t (hasDerivAt_id' t).neg,by rwa [abs_neg]⟩

theorem grow {B C r a b : ℝ} {Y : ℝ → ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (ha : a ∈ Icc (-r) 0) (hb : b ∈ Icc 0 r)
    (I : Y 0 ≤ B) (D : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt Y d t ∧ |d| ≤ C * Y t) :
    ∀ t ∈ Icc a b, Y t ≤ B * Real.exp (C*r) := by
  intro t ht
  rcases le_total 0 t with l|l
  · exact grow_right hB hC hb I (fun s h => D s ⟨ha.2.trans h.1,h.2⟩) t ⟨l,ht.2⟩
  have L : -a ∈ Icc 0 r := ⟨neg_nonneg.mpr ha.2,neg_le.mp ha.1⟩
  have H := grow_right (Y:=fun y => Y (-y)) hB hC L (by simpa using I)
    (fun s h => reflect_rate (D _ ⟨le_neg.mpr h.2,(neg_nonpos.mpr h.1).trans hb.1⟩))
    (-t) ⟨neg_nonneg.mpr l,neg_le_neg ht.1⟩
  rwa [neg_neg] at H

private theorem startup_right {B C r b : ℝ} {Y : ℝ → ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hb : b ∈ Icc 0 r) (gap : Real.exp (C*r) < 2)
    (hY : ContinuousOn Y (Icc 0 b)) (I : Y 0 ≤ B)
    (D : ∀ t ∈ Icc 0 b, Y t ≤ 2*B → ∃ d : ℝ, HasDerivAt Y d t ∧ |d| ≤ C * Y t) :
    ∀ t ∈ Icc 0 b, Y t ≤ 2*B := by
  let S := {t | Y t ≤ 2*B}
  have close : IsClosed (S ∩ Icc 0 b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le hY continuousOn_const
  have init : 0 ∈ S := by change Y 0 ≤ 2*B; linarith
  suffices Icc 0 b ⊆ S from fun _ h => this h
  apply close.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset init
  intro t ht h
  have H := grow_right hB hC (show t ∈ Icc 0 r from ⟨ht.1,ht.2.le.trans hb.2⟩) I
    (fun y m => D y ⟨m.1,m.2.trans ht.2.le⟩ (h m)) t ⟨ht.1,le_rfl⟩
  have lt : Y t < 2*B := H.trans_lt (by rw [mul_comm (2:ℝ)]; exact mul_lt_mul_of_pos_left gap hB)
  obtain ⟨_,hd,_⟩ := D t (Ico_subset_Icc_self ht) lt.le
  exact mem_nhdsWithin_of_mem_nhds (hd.continuousAt (Iic_mem_nhds lt))

theorem startup {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℝ), a ∈ Icc (-r) 0 → b ∈ Icc 0 r →
      ∀ Y : ℝ → ℝ, ContinuousOn Y (Icc a b) → Y 0 ≤ B →
        (∀ t ∈ Icc a b, Y t ≤ 2*B → ∃ d : ℝ, HasDerivAt Y d t ∧ |d| ≤ C * Y t) →
        ∀ t ∈ Icc a b, Y t ≤ 2*B := by
  have small : {s : ℝ | Real.exp (C*s) < 2} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt (continuous_const.mul continuous_id).rexp continuous_const).mem_nhds
      (by change Real.exp (C*0) < 2; norm_num)
  obtain ⟨r,hr,M⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds small)
  have gap : Real.exp (C*r) < 2 := M ⟨hr.le,le_rfl⟩
  refine ⟨r,hr,?_⟩
  intro a b ha hb Y hY I D t ht
  rcases le_total 0 t with l|l
  · exact startup_right hB hC hb gap (hY.mono (Icc_subset_Icc_left ha.2)) I
      (fun s h => D s ⟨ha.2.trans h.1,h.2⟩) t ⟨l,ht.2⟩
  have L : -a ∈ Icc 0 r := ⟨neg_nonneg.mpr ha.2,neg_le.mp ha.1⟩
  have m : MapsTo (fun s : ℝ => -s) (Icc 0 (-a)) (Icc a b) :=
    fun _ h => ⟨le_neg.mpr h.2,(neg_nonpos.mpr h.1).trans hb.1⟩
  have H := startup_right (Y:=fun s => Y (-s)) hB hC L gap
    (hY.comp continuous_neg.continuousOn m) (by simpa using I)
    (fun _ h v => reflect_rate (D _ (m h) v)) (-t) ⟨neg_nonneg.mpr l,neg_le_neg ht.1⟩
  rwa [neg_neg] at H

#print axioms grow
#print axioms startup
end EMKG.Full.Geometry.Charged.Jets.Torus
