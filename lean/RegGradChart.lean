import RegGradMove

/-! Compact constants for the value and spatial variation of the
mixed increment. Their choice precedes the mesh and the error. -/
noncomputable section
namespace EMKG.Full.Selector.Rect
open Set
open scoped ContDiff
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {L C : ℝ}

structure Control (S : Set E) (f : E → F) (C L : ℝ) : Prop where
  size : ∀ {q d z : E} {h : ℝ}, Box S q d z → 0 ≤ h → ‖d‖ ≤ C*h →
    ‖diff f q d z‖ ≤ L*h*‖z‖
  move : ∀ {q d z q' d' z' : E} {h : ℝ}, Box S q d z → Box S q' d' z' → 0 ≤ h →
    ‖d‖ ≤ C*h → ‖d'‖ ≤ C*h → ‖q'-q‖ ≤ C*h → ‖d'-d‖ ≤ C*h^2 →
    ‖diff f q' d' z' - diff f q d z‖ ≤ L*h*(‖z'-z‖ + h*(‖z'‖ + ‖z‖))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Control.mono {M : ℝ} (H : Control S f C L) (le : L ≤ M) :
    Control S f C M := by
  constructor
  · intro q d z h B hh hd
    exact (H.size B hh hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hh) (norm_nonneg _))
  · intro q d z q' d' z' h B B' hh hd hd' hq hdif
    exact (H.move B B' hh hd hd' hq hdif).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hh) (by positivity))

theorem compact (hc : IsCompact S) (hv : Convex ℝ S) (hC : 0 ≤ C)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    ∃ L : ℝ, 0 ≤ L ∧ Control S f C L := by
  have d1 (x : E) (hx : x ∈ S) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
    (hf x hx).fderiv_right (by simp)
  have d2 (x : E) (hx : x ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x :=
    ((d1 x hx).fderiv_right (m := ∞) (by simp)).of_le (by simp)
  have ca : ContDiffOn ℝ 1 (fderiv ℝ f) S :=
    fun x hx => ((d1 x hx).of_le (by simp)).contDiffWithinAt
  have cb : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) S :=
    fun x hx => (d2 x hx).contDiffWithinAt
  obtain ⟨A,hA⟩ := ca.exists_lipschitzOnWith one_ne_zero hv hc
  obtain ⟨B,hB⟩ := cb.exists_lipschitzOnWith one_ne_zero hv hc
  have h₁ := A.coe_nonneg
  have h₂ := B.coe_nonneg
  have hf' (x : E) (hx : x ∈ S) := (hf x hx).differentiableAt (by simp)
  have hgd (x : E) (hx : x ∈ S) := (d1 x hx).differentiableAt (by simp)
  have lip (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) := hA.norm_sub_le hx hy
  have lip' (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ S) := hB.norm_sub_le hx hy
  refine ⟨(B:ℝ)*C^2 + (A:ℝ)*C,by positivity,?_,?_⟩
  · intro q d z h R hh hd
    apply (bound hv hf' lip R).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left hd h₁).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hh
  · intro q d z q' d' z' h R R' hh hd hd' hq hdif
    exact moving hv hf' lip (fun _ _ _ r => bound hv hgd lip' r)
      R R' h₁ h₂ hC hh hd hd' hq hdif

#print axioms compact
end EMKG.Full.Selector.Rect
