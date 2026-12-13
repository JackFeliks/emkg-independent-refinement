import Mathlib

/-! A difference estimate for the actual scaled coefficient increments.
Only the two endpoint errors and the compatible difference of their
increments enter the bound. There is no factor |a| in the constant. -/
noncomputable section
namespace EMKG
open Set
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem edge_variation (M : E → F) (S : Set E) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ X ∈ S, ContDiffAt ℝ 2 M X) (R : ℝ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (x y : E), x ∈ S → y ∈ S → ‖a • (y-x)‖ ≤ R →
      ‖a • (M y - M x)‖ ≤ C ∧
      ∀ (u v : E) (δ : ℝ), u ∈ S → v ∈ S → ‖x-u‖ ≤ δ → ‖y-v‖ ≤ δ →
        ‖a • ((y-x)-(v-u))‖ ≤ δ →
        ‖a • (M y-M x) - a • (M v-M u)‖ ≤ C * δ := by
  let D := fderiv ℝ M
  have hd (x : E) (hx : x ∈ S) : ContDiffAt ℝ 1 D x :=
    (hs x hx).fderiv_right (by norm_num)
  obtain ⟨K,hK⟩ := ContDiffOn.exists_lipschitzOnWith
    (show ContDiffOn ℝ 1 D S from fun x hx => (hd x hx).contDiffWithinAt) one_ne_zero hv hc
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := D)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  let L := |A|
  have hL : 0 ≤ L := abs_nonneg _
  have bound (z : E) (hz : z ∈ S) : ‖D z‖ ≤ L := (hA z hz).trans (le_abs_self _)
  let C := L * R + (K : ℝ) * R + L
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro a x y hx hy hxy
  constructor
  · have h₀ := hv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hs z hz).differentiableAt (by norm_num)) bound hx hy
    rw [norm_smul] at hxy ⊢
    calc
      _ ≤ ‖a‖ * (L * ‖y-x‖) := mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)
      _ = L * (‖a‖ * ‖y-x‖) := by ring
      _ ≤ L * R := mul_le_mul_of_nonneg_left hxy hL
      _ ≤ C := by unfold C; linarith [mul_nonneg K.coe_nonneg hr]
  intro u v δ hu hv' hxu hyv hδ
  let p := fun t : ℝ => x + t • (y-x)
  let q := fun t : ℝ => u + t • (v-u)
  let f := fun t : ℝ => a • (M (p t) - M (q t))
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : p t ∈ S := hv.add_smul_sub_mem hx hy ht
  have hq (t : ℝ) (ht : t ∈ Icc 0 1) : q t ∈ S := hv.add_smul_sub_mem hu hv' ht
  have hpq (t : ℝ) (ht : t ∈ Icc 0 1) : ‖p t - q t‖ ≤ δ := by
    have hh := (convex_closedBall (0 : E) δ).add_smul_sub_mem
      (x := x-u) (y := y-v) (by simpa using hxu) (by simpa using hyv) ht
    rw [show p t - q t = x-u + t • ((y-v)-(x-u)) by unfold p q; module]
    simpa using hh
  have hline (x y : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • (y-x)) (y-x) t := by
    simpa using! (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
  have d (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt f (a • (D (p t) (y-x) - D (q t) (v-u))) t :=
    ((((hs _ (hp t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hline x y t)).fun_sub
       (((hs _ (hq t ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (hline u v t))).const_smul a
  have b (t : ℝ) (ht : t ∈ Icc 0 1) : ‖deriv f t‖ ≤ C * δ := by
    rw [(d t ht).deriv, show a • (D (p t) (y-x) - D (q t) (v-u)) =
      (D (p t) - D (q t)) (a • (y-x)) + D (q t) (a • ((y-x)-(v-u))) by
        simp only [map_smul, map_sub, sub_apply]; module]
    have hp' := (hK.norm_sub_le (hp t ht) (hq t ht)).trans
      (mul_le_mul_of_nonneg_left (hpq t ht) K.coe_nonneg)
    have hδ₀ := (norm_nonneg _).trans hxu
    calc
      _ ≤ (K : ℝ) * δ * R + L * δ :=
        (norm_add_le _ _).trans (add_le_add
          (((D (p t) - D (q t)).le_of_opNorm_le hp' _).trans
            (mul_le_mul_of_nonneg_left hxy (by positivity)))
          (((D (q t)).le_of_opNorm_le (bound _ (hq t ht)) _).trans
            (mul_le_mul_of_nonneg_left hδ hL)))
      _ ≤ _ := by unfold C; linarith [mul_nonneg (mul_nonneg hL hr) hδ₀]
  have hb := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt) b (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have he : a • (M y-M x) - a • (M v-M u) = f 1 - f 0 := by
    simp only [f, p, q, one_smul, zero_smul, add_zero, add_sub_cancel]
    module
  rw [he]
  simpa only [sub_zero, norm_one, mul_one] using hb

end EMKG
