import UCBase

/-! The second signed-length derivative is uniformly bounded and Lipschitz
on the common slab by the third differential estimate. -/
noncomputable section
namespace EMKG.Full.Length
open Set PositiveStep
open scoped ContDiff
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {ι : Type}

abbrev StagePoint := ℝ × ProfilePoint

def lengthD (f : StagePoint → CanonicalPoint) (z : StagePoint) :=
  fderiv ℝ f z (1,0)

private theorem partial_length {f : StagePoint → CanonicalPoint} (h : ContDiff ℝ ∞ f)
    (p : ProfilePoint) :
    deriv (fun s => f (s,p)) = fun s => lengthD f (s,p) := by
  funext s
  exact ((h.differentiable (by simp) (s,p)).hasFDerivAt.comp_hasDerivAt_of_eq s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s p)) rfl).deriv

theorem uniform_length (T : ℝ) (F : ι → StagePoint → CanonicalPoint)
    (hf : ∀ a, ContDiff ℝ ∞ (F a))
    (h : UC 1 (fun a => lengthD (lengthD (F a)))) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ a, LengthBound T P (F a) := by
  let K := Icc (-1:ℝ) 1 ×ˢ slabBox T 1
  have hc : IsCompact K := isCompact_Icc.prod (box_compact T 1)
  have hv : Convex ℝ K := (convex_Icc _ _).prod (box_convex T 1)
  obtain ⟨B,hB,bnd⟩ := h.bound K hc 0 (by decide)
  obtain ⟨L,hL,dbnd⟩ := h.bound K hc 1 (by decide)
  refine ⟨max B L,hB.trans (le_max_left _ _),?_⟩
  intro a
  have hd : ContDiff ℝ ∞ (lengthD (F a)) :=
    (contDiff_infty_iff_fderiv.mp (hf a)).2.clm_apply contDiff_const
  have lip (x y : StagePoint) (hx : x ∈ K) (hy : y ∈ K) :
      ‖lengthD (lengthD (F a)) y - lengthD (lengthD (F a)) x‖ ≤ L*‖y-x‖ :=
    hv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (h.smooth a).differentiable (by simp) z)
      (fun z hz => by simpa only [norm_iteratedFDeriv_one] using dbnd a z hz) hx hy
  intro s hs p hp
  dsimp only
  rw [partial_length (hf a) p,partial_length hd p]
  constructor
  · have bd := bnd a (s,p) ⟨hs,hp⟩
    rw [norm_iteratedFDeriv_zero] at bd
    exact bd.trans (le_max_left _ _)
  · intro q hq _ _
    rw [partial_length (hf a) q,partial_length hd q]
    have hn : ‖(s,p)-(s,q)‖ ≤ ‖p-q‖ := by
      refine norm_prod_le_iff.mpr ⟨?_,le_rfl⟩
      simp only [Prod.fst_sub,sub_self,norm_zero,norm_nonneg]
    exact (lip (s,q) (s,p) ⟨hs,hq⟩ ⟨hs,hp⟩).trans
      (mul_le_mul (le_max_right _ _) hn (norm_nonneg _) (hL.trans (le_max_right _ _)))

#print axioms uniform_length
end EMKG.Full.Length
