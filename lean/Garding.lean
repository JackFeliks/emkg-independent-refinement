import Relative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-!
A finite-dimensional lower bound for relative energy. The mesh parameter
and all slots belong to a fixed local space. The penalty may vanish on an
entire subspace. Strict positivity of the Hessian is needed only in those
directions and only at zero mesh parameter.
-/
noncomputable section
namespace EMKG
open Set Relative

private theorem positive_margin {α : Type*} [TopologicalSpace α]
    {K : Set α} {g : α → ℝ} (hc : IsCompact K) (hg : ContinuousOn g K)
    (hp : ∀ z ∈ K, 0 < g z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ g z := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, zero_lt_one, by simp [h]⟩
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn h hg
  exact ⟨g z, hp z hz, isMinOn_iff.mp hm⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compactness on the unit sphere gives a uniform margin. At each point
either the Hessian already has that margin or the penalty is bounded below. -/
theorem garding_hessian [FiniteDimensional ℝ E] (f p H : E → ℝ) (S : Set E)
    (hc : IsCompact S) (hs : ∀ x ∈ S, ContDiffAt ℝ 3 f x)
    (hp : Continuous p) (hpn : ∀ w, 0 ≤ p w)
    (hph : ∀ (t : ℝ) (w : E), p (t • w) = t ^ 2 * p w)
    (hH : Continuous H)
    (hpos : ∀ j ∈ S, H j = 0 → ∀ w : E, w ≠ 0 → p w = 0 → 0 < hess f j w w) :
    ∃ η c L : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ L ∧ ∀ j ∈ S, |H j| ≤ η →
      ∀ w : E, c * ‖w‖ ^ 2 ≤ hess f j w w + L * p w := by
  let K := S ×ˢ Metric.sphere (0 : E) 1
  let A := fun z : E × E => hess f z.1 z.2 z.2
  let B := fun z : E × E => |H z.1| + p z.2
  have hK : IsCompact K := hc.prod (isCompact_sphere _ _)
  have he (j : E) (hj : j ∈ S) : ContinuousAt (hess f) j := by
    have h₁ : ContDiffAt ℝ 2 (grad f) j := (hs j hj).fderiv_right (by norm_num)
    have h₂ : ContDiffAt ℝ 1 (hess f) j := h₁.fderiv_right (by norm_num)
    exact h₂.continuousAt
  have ha : ContinuousOn A K := by
    intro z hz
    have hcomp : ContinuousAt (fun t : E × E => hess f t.1) z :=
      (he z.1 hz.1).comp continuousAt_fst
    exact ((hcomp.clm_apply continuousAt_snd).clm_apply continuousAt_snd).continuousWithinAt
  have hb : ContinuousOn B K :=
    ((hH.comp continuous_fst).abs.add (hp.comp continuous_snd)).continuousOn
  have hgood (z : E × E) (hz : z ∈ K) : 0 < max (A z) (B z) := by
    by_cases h : 0 < B z
    · exact h.trans_le (le_max_right _ _)
    have h₀ : |H z.1| + p z.2 ≤ 0 := le_of_not_gt h
    have hj : H z.1 = 0 := abs_eq_zero.mp (le_antisymm
      (by linarith only [h₀, hpn z.2]) (abs_nonneg _))
    have hw : z.2 ≠ 0 := by
      have hw : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
      intro hzero
      simp [hzero] at hw
    have hp₀ : p z.2 = 0 := by linarith only [h₀, abs_nonneg (H z.1), hpn z.2]
    exact (hpos z.1 hz.1 hj z.2 hw hp₀).trans_le (le_max_left _ _)
  obtain ⟨δ, hδ, hmin⟩ := positive_margin hK (ha.sup hb) hgood
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ha
  let L := (δ + |M|) / (δ / 2)
  have hl : 0 ≤ L := by unfold L; positivity
  have unit (j : E) (hj : j ∈ S) (hmesh : |H j| ≤ δ / 2)
      (u : E) (hu : ‖u‖ = 1) : δ ≤ hess f j u u + L * p u := by
    have hz : (j, u) ∈ K := ⟨hj, by simpa [Metric.mem_sphere] using hu⟩
    have hor : δ ≤ max (hess f j u u) (|H j| + p u) := hmin (j, u) hz
    rcases le_max_iff.mp hor with h | h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg hl (hpn u)))
    have hh : δ / 2 ≤ p u := by linarith
    have ht := mul_le_mul_of_nonneg_left hh hl
    have hprod : L * (δ / 2) = δ + |M| := div_mul_cancel₀ _ (by positivity)
    have ha' : |hess f j u u| ≤ |M| := by
      rw [← Real.norm_eq_abs]
      exact (hM (j, u) hz).trans (le_abs_self _)
    linarith only [ht, hprod, (abs_le.mp ha').1]
  refine ⟨δ / 2, δ, L, by positivity, hδ, hl, ?_⟩
  intro j hj hmesh w
  by_cases hw : w = 0
  · subst w
    simpa using mul_nonneg hl (hpn 0)
  let u := ‖w‖⁻¹ • w
  have hn := norm_pos_iff.mpr hw
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖w‖⁻¹ • w from rfl, norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have heq : ‖w‖ • u = w := smul_inv_smul₀ hn.ne' _
  have hscl : hess f j w w + L * p w =
      ‖w‖ ^ 2 * (hess f j u u + L * p u) := by
    calc
      _ = hess f j (‖w‖ • u) (‖w‖ • u) + L * p (‖w‖ • u) := by rw [heq]
      _ = _ := by
        simp only [hph, map_smul, smul_apply, smul_eq_mul]
        ring
  rw [hscl, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (unit j hj hmesh u hu) (sq_nonneg _)

private theorem monotone_unit (F G : ℝ → ℝ)
    (hd : ∀ t ∈ Icc 0 1, HasDerivAt F (G t) t)
    (hn : ∀ t ∈ Icc 0 1, 0 ≤ G t) : MonotoneOn F (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hn t (interior_subset ht))

/-- Lower Taylor estimate on the unit interval. The bound b may have
either sign, so it can already include the subtracted penalty. -/
private theorem scalar_lower (F G J : ℝ → ℝ) (b : ℝ)
    (hf : ∀ t ∈ Icc 0 1, HasDerivAt F (G t) t)
    (hg : ∀ t ∈ Icc 0 1, HasDerivAt G (J t) t)
    (hj : ∀ t ∈ Icc 0 1, b ≤ J t) :
    b / 2 ≤ F 1 - F 0 - G 0 := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hmono : MonotoneOn (fun s => G s - s * b) (Icc 0 1) := by
    apply monotone_unit _ (fun s => J s - b)
    · intro t ht
      simpa only [one_mul] using (hg t ht).fun_sub ((hasDerivAt_id' t).mul_const b)
    · exact fun t ht => sub_nonneg.mpr (hj t ht)
  have hmono' : MonotoneOn (fun s => F s - s * G 0 - s ^ 2 * (b / 2)) (Icc 0 1) := by
    apply monotone_unit _ (fun s => G s - G 0 - s * b)
    · intro t ht
      have hd := ((hf t ht).fun_sub ((hasDerivAt_id' t).mul_const (G 0))).fun_sub
        (((hasDerivAt_id' t).pow 2).mul_const (b / 2))
      apply hd.congr_deriv
      norm_num
      ring
    · intro t ht
      have he := hmono h₀ ht ht.1
      simp only [zero_mul, sub_zero] at he
      linarith
  have he := hmono' h₀ h₁ zero_le_one
  norm_num at he
  linarith

/-- An exact directional second derivative along the segment suffices.
Only the values of f on a neighbourhood of each point of the segment
need to be smooth. -/
theorem relative_lower_segment (f : E → ℝ) (x y : E) (b : ℝ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (y + t • (x - y)))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, b ≤ hess f (y + t • (x - y)) (x - y) (x - y)) :
    b / 2 ≤ rel f x y := by
  let w := x - y
  let γ := fun t : ℝ => y + t • w
  have hd (t : ℝ) : HasDerivAt γ w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add y
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (γ s)) (grad f (γ t) w) t :=
    ((hs t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => grad f (γ s) w) (hess f (γ t) w w) t := by
    have H : ContDiffAt ℝ 2 (grad f) (γ t) := (hs t ht).fderiv_right (by norm_num)
    have h := ((H.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hd t)).clm_apply
      (hasDerivAt_const t w)
    simpa only [Function.comp_apply, map_zero, add_zero, hess] using h
  have h := scalar_lower (fun s => f (γ s)) (fun s => grad f (γ s) w)
    (fun s => hess f (γ s) w w) b hf hg hb
  simpa only [γ, w, one_smul, zero_smul, add_zero, add_sub_cancel, add_sub_cancel_right,
    rel] using h

/-- A single set of constants works for all nearby mesh levels. Linear H
ensures the segment between the two states stays in the permitted slab. -/
theorem garding [FiniteDimensional ℝ E] (f p : E → ℝ) (H : E →L[ℝ] ℝ) (S : Set E)
    (hc : IsCompact S) (hv : Convex ℝ S) (hs : ∀ x ∈ S, ContDiffAt ℝ 3 f x)
    (hp : Continuous p) (hpn : ∀ w, 0 ≤ p w)
    (hph : ∀ (t : ℝ) (w : E), p (t • w) = t ^ 2 * p w)
    (hpos : ∀ j ∈ S, H j = 0 → ∀ w : E, w ≠ 0 → p w = 0 → 0 < hess f j w w) :
    ∃ η c L : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S,
      |H x| ≤ η → |H y| ≤ η → c * ‖x - y‖ ^ 2 ≤ rel f x y + L * p (x - y) := by
  obtain ⟨η, c, L, hη, hc', hl, lower⟩ :=
    garding_hessian f p H S hc hs hp hpn hph H.continuous hpos
  refine ⟨η, c / 2, L / 2, hη, by positivity, by positivity, ?_⟩
  intro x hx y hy hX hY
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |H (y + t • (x - y))| ≤ η := by
    rw [map_add, map_smul, map_sub]
    apply abs_le.mpr
    exact (convex_Icc (-η) η : Convex ℝ (Icc (-η) η)).add_smul_sub_mem
      (abs_le.mp hY) (abs_le.mp hX) ht
  have Hseg := relative_lower_segment f x y (c * ‖x - y‖ ^ 2 - L * p (x - y))
    (fun t ht => hs _ (hv.add_smul_sub_mem hy hx ht))
    (fun t ht => sub_le_iff_le_add.mpr
      (lower _ (hv.add_smul_sub_mem hy hx ht) (hm t ht) (x - y)))
  linarith only [Hseg]

#print axioms garding_hessian
#print axioms relative_lower_segment
#print axioms garding
end EMKG
