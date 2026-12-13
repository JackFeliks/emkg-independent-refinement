import FastProject

/-! A bounded configuration velocity and a mesh-scaled momentum bound
control the full observed velocity. Each raw curl costs four link values.
No relation between space and time steps enters the estimate. -/
noncomputable section
namespace EMKG.Full.Length
open Repair.Midpoint.Gauge (Shifts edge turn step rawCurl)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h M : ℝ}

private theorem scaled_pair {z : E × F}
    (l : |h| * ‖z.1‖ ≤ M) (r : |h| * ‖z.2‖ ≤ M) : |h| * ‖z‖ ≤ M := by
  rw [← Real.norm_eq_abs, ← norm_smul, norm_prod_le_iff,
    Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_eq_abs]
  exact ⟨l,r⟩

private theorem scaled_pi {f : Fin 3 → E}
    (u : ∀ i, |h| * ‖f i‖ ≤ M) : |h| * ‖f‖ ≤ M := by
  rw [← Real.norm_eq_abs, ← norm_smul]
  apply (pi_norm_le_iff_of_nonempty _).mpr
  intro i
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact u i

omit [NormedSpace ℝ E] in
private theorem scaled_zero (h : ℝ) (hm : 0 ≤ M) : |h| * ‖(0 : E)‖ ≤ M := by
  rw [norm_zero,mul_zero]
  exact hm

private theorem scaled_inv (h : ℝ) (u : E) : |h| * ‖h⁻¹ • u‖ ≤ ‖u‖ := by
  by_cases hh : h = 0
  · rw [hh,abs_zero,zero_mul]
    exact norm_nonneg _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hh),
      one_mul]

private theorem scaled_center (h : ℝ) (u : E) : |h| * ‖(2*h)⁻¹ • u‖ ≤ ‖u‖ := by
  have hh : |h| ≤ |2*h| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg h]
  exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans (scaled_inv _ _)

private theorem scaled_signed (h : ℝ) (σ : Bool) (u : E) :
    |h| * ‖(step h σ)⁻¹ • u‖ ≤ ‖u‖ := by
  have eq : |step h σ| = |h| := by cases σ <;> simp [step]
  rw [← eq]
  exact scaled_inv _ _

variable {I : Type} (T : Shifts I) (h : ℝ) (a : Phase I) {M : ℝ}
    (hM : 0 ≤ M)
    (ha : ∀ i, ‖a.1.1 i‖ ≤ M ∧ (∀ j, |a.2.1.1 j i| ≤ M) ∧ ‖a.2.1.2 i‖ ≤ M ∧
      |h| * ‖a.1.2 i‖ ≤ M ∧ (∀ j, |h| * |a.2.2.1 j i| ≤ M) ∧ |h| * ‖a.2.2.2 i‖ ≤ M)

include ha in
private theorem speed_link (σ : Bool) (j : Fin 3) (i : I) :
    |edge T σ a.2.1.1 j i| ≤ M := by
  cases σ
  · exact (ha ((T j).symm i)).2.1 j
  · exact (ha i).2.1 j

include ha in
private theorem speed_curl (σ : Bool) (i : I) (j k : Fin 3) :
    |h| * ‖rawCurl T h σ a.2.1.1 j k i‖ ≤ 4*M := by
  have side (p q : Fin 3) :
      |h| * ‖(edge T σ a.2.1.1 p (turn T σ q i) - edge T σ a.2.1.1 p i) / step h σ‖ ≤
      M + M := by
    rw [div_eq_inv_mul, ← smul_eq_mul]
    apply (scaled_signed h σ _).trans
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (speed_link T h a ha σ p _) (speed_link T h a ha σ p _))
  unfold rawCurl
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg h)).trans ?_
  rw [mul_add]
  exact (add_le_add (side k j) (side j k)).trans (by linarith)

include ha hM in
private theorem side_control (σ : Bool) (i : I) :
    let s := MatterLift.signed T h σ i a.2
    ‖s - fastSide s‖ ≤ M ∧ |h| * ‖fastSide s‖ ≤ 4*M := by
  have h4 : 0 ≤ 4*M := by positivity
  have hm4 : M ≤ 4*M := by linarith
  constructor
  · refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,
      norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,?_⟩⟩
    all_goals simp only [fastSide,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero]
    · apply (pi_norm_le_iff_of_nonempty _).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact speed_link T h a ha σ j i
    · exact hM
    · exact (pi_norm_le_iff_of_nonempty _).mpr fun j => (ha (turn T σ j i)).2.2.1
    · exact hM
    · exact hM
  · refine scaled_pair (scaled_pair (scaled_zero h h4) ?_)
      (scaled_pair (scaled_pair (scaled_zero h h4) ?_) ?_)
    · apply scaled_pi
      intro j
      rw [Real.norm_eq_abs]
      cases σ
      · exact ((ha ((T j).symm i)).2.2.2.2.1 j).trans hm4
      · exact ((ha i).2.2.2.2.1 j).trans hm4
    · apply scaled_pi
      intro j
      let x := turn T σ j i
      apply (scaled_signed h σ (a.2.1.2 x - a.2.1.2 i)).trans
      exact (norm_sub_le _ _).trans
        ((add_le_add (ha x).2.2.1 (ha i).2.2.1).trans (by linarith))
    · exact scaled_pi fun j => scaled_pi fun k => speed_curl T h a ha σ i j k

include ha hM in
private theorem gravity_control (i : I) :
    |h| * ‖(observeG T h i a.1).2‖ ≤ 4*M := by
  have hm4 : M ≤ 4*M := by linarith
  refine scaled_pair ((ha i).2.2.2.1.trans hm4) (scaled_pair ?_ ?_)
  · apply scaled_pi
    intro j
    apply (scaled_center h (a.1.1 (T j i) - a.1.1 ((T j).symm i))).trans
    exact (norm_sub_le _ _).trans
      ((add_le_add (ha (T j i)).1 (ha ((T j).symm i)).1).trans (by linarith))
  · apply scaled_pi
    intro j
    apply (scaled_center h
      (a.1.1 (T j i) + a.1.1 ((T j).symm i) - (2 : ℝ) • a.1.1 i)).trans
    refine (norm_sub_le _ _).trans ?_
    have hp := (norm_add_le _ _).trans (add_le_add (ha (T j i)).1 (ha ((T j).symm i)).1)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hp,(ha i).1]

variable [Fintype I]

include ha hM in
theorem fast_observed (i : I) :
    ‖J T h i a - fast (J T h i a)‖ ≤ M ∧ |h| * ‖fast (J T h i a)‖ ≤ 4*M := by
  have h4 : 0 ≤ 4*M := by positivity
  have hp := side_control T h a hM ha true i
  have hn := side_control T h a hM ha false i
  constructor
  · generalize hz : J T h i a = z
    have hh : z.1 = 0 := by rw [← hz]; rfl
    have hx : ‖z.2.1.1‖ ≤ M := by rw [← hz]; exact (ha i).1
    have hφ : ‖z.2.2.1.1‖ ≤ M := by rw [← hz]; exact (ha i).2.2.1
    refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr
      ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,norm_prod_le_iff.mpr
        ⟨norm_prod_le_iff.mpr ⟨?_,?_⟩,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩⟩⟩
    all_goals simp only [fast,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,hh]
    · exact hM
    · exact hx
    · exact hM
    · exact hφ
    · exact hM
    · rw [← hz]
      exact hp.1
    · rw [← hz]
      exact hn.1
  · exact scaled_pair (scaled_zero h h4) (scaled_pair
      (scaled_pair (scaled_zero h h4) (gravity_control T h a hM ha i))
      (scaled_pair (scaled_pair (scaled_zero h h4)
        ((ha i).2.2.2.2.2.trans (by linarith))) (scaled_pair hp.2 hn.2)))

#print axioms fast_observed
end EMKG.Full.Length
