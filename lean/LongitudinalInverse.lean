import Mathlib

/-! A uniform positive lower derivative bound gives a global real inverse.
The parameter-dependent inverse is smooth by the scalar implicit function theorem. -/
noncomputable section
namespace EMKG.Full.Geometry.Longitudinal
open Set Filter Function
open scoped ContDiff Topology

theorem bijective_of_slope {f : ℝ → ℝ} (hf : Differentiable ℝ f) {m : ℝ}
    (hm : 0 < m) (lower : ∀ x, m ≤ deriv f x) : Bijective f := by
  refine ⟨(strictMono_of_deriv_pos fun x => hm.trans_le (lower x)).injective,?_⟩
  intro b
  let w := (b - f 0) / m
  have hw : m*w = b - f 0 := by dsimp [w]; field_simp
  have L := mul_sub_le_image_sub_of_le_deriv hf lower (min_le_left 0 w)
  have R := mul_sub_le_image_sub_of_le_deriv hf lower (le_max_left 0 w)
  have L' := mul_le_mul_of_nonneg_left (min_le_right 0 w) hm.le
  have R' := mul_le_mul_of_nonneg_left (le_max_right 0 w) hm.le
  exact mem_range_of_exists_le_of_exists_ge hf.continuous
    ⟨min 0 w,by linarith⟩ ⟨max 0 w,by linarith⟩

theorem smooth_root {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} {Y : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (root : ∀ x y, F (x,y) = 0 ↔ y=Y x)
    (diff : ∀ x, ∃ d ≠ 0, HasDerivAt (fun y => F (x,y)) d (Y x)) : ContDiff ℝ ∞ Y := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let z := (x,Y x)
  let L := (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E ℝ)
  obtain ⟨d,hd,D⟩ := diff x
  have rate := ((hF.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt (Y x)
    ((hasDerivAt_const (Y x) x).prodMk (hasDerivAt_id' (Y x)))
  have l : L 1 = d := rate.unique D
  have inv : L.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd),?_⟩
    apply ContinuousLinearMap.ext
    intro a
    have H := L.map_smul a (1 : ℝ)
    simp only [smul_eq_mul,mul_one,l] at H
    exact H.symm
  have c := hF.contDiffAt (x := z)
  have p : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have g := c.contDiffAt_implicitFunction p inv
  apply g.congr_of_eventuallyEq
  filter_upwards [c.eventually_apply_implicitFunction p inv] with w ew
  have e0 : F z = 0 := (root x _).mpr rfl
  exact ((root w _).mp (ew.trans e0)).symm

/-- Smooth global inverse in the last real coordinate. -/
def fiberInv {E : Type*} (f : E × ℝ → ℝ) (x : E) (b : ℝ) : ℝ := invFun (fun y => f (x,y)) b

theorem fiberInv_left {E : Type*} {f : E × ℝ → ℝ} (h : ∀ x, Bijective (fun y => f (x,y))) (x : E) (y : ℝ) :
    fiberInv f x (f (x,y)) = y := leftInverse_invFun (h x).1 y

theorem fiberInv_right {E : Type*} {f : E × ℝ → ℝ} (h : ∀ x, Bijective (fun y => f (x,y))) (x : E) (b : ℝ) :
    f (x, fiberInv f x b) = b := rightInverse_invFun (h x).2 b

theorem smooth_fiberInv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ x, Bijective (fun y => f (x,y)))
    (d : ∀ x y, deriv (fun v => f (x,v)) y ≠ 0) :
    ContDiff ℝ ∞ (fun w : E × ℝ => fiberInv f w.1 w.2) := by
  let F : (E × ℝ) × ℝ → ℝ := fun w => f (w.1.1,w.2) - w.1.2
  have hc : ContDiff ℝ ∞ F := (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
    (contDiff_snd.comp contDiff_fst)
  apply smooth_root (F := F) hc
  · intro w y
    change f (w.1,y) - w.2 = 0 ↔ _
    rw [sub_eq_zero,← fiberInv_right h w.1 w.2]
    simp only [fiberInv_left h,(h w.1).injective.eq_iff]
  · intro w
    let y := fiberInv f w.1 w.2
    have D : Differentiable ℝ (fun s : ℝ => f (w.1,s)) :=
      (hf.differentiable (by simp)).comp (by fun_prop : Differentiable ℝ (fun s : ℝ => (w.1,s)))
    exact ⟨_,d w.1 y,(D y).hasDerivAt.sub_const w.2⟩

#print axioms smooth_fiberInv
end EMKG.Full.Geometry.Longitudinal
