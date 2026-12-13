import TimeJetBase

/-! Initial contact is preserved by products and smooth pointwise maps.
Smoothness of the map is only needed at points of the two images. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open scoped ContDiff
set_option maxHeartbeats 1300000
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} {f g : SpaceTime → V} {u v : SpaceTime → W}

private theorem dt_pair (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) :
    dt (fun z => (f z,u z)) = fun z => (dt f z,dt u z) := by
  funext z
  have H := (hf.differentiable (by simp) z).hasFDerivAt.prodMk
    (hu.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L : SpaceTime →L[ℝ] V × W => L timeAxis) H.fderiv

private theorem D_pair (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    D k (fun z => (f z,u z)) = fun z => (D k f z,D k u z) := by
  induction k generalizing f u with
  | zero => rfl
  | succ k ih =>
    simp only [D,dt_pair hf hu]
    exact ih (smooth_dt hf) (smooth_dt hu)

theorem Contact.pair (h : Contact n f g) (k : Contact n u v)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Contact n (fun z => (f z,u z)) (fun z => (g z,v z)) := by
  intro i hi x
  simp only [D_pair hf hu,D_pair hg hv,h i hi x,k i hi x]

private def tangent (F : V → W) (p : V × V) := fderiv ℝ F p.1 p.2

private theorem tangent_smooth {F : V → W} {p : V × V}
    (h : ContDiffAt ℝ ∞ F p.1) : ContDiffAt ℝ ∞ (tangent F) p :=
  (((h.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_fst).clm_apply contDiffAt_snd)

private theorem dt_comp {F : V → W} (hf : ContDiff ℝ ∞ f)
    (hF : ∀ z, ContDiffAt ℝ ∞ F (f z)) :
    dt (fun z => F (f z)) = fun z => tangent F (f z,dt f z) := by
  funext z
  have H := ((hF z).differentiableAt (by simp)).hasFDerivAt.comp z
    (hf.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L : SpaceTime →L[ℝ] W => L timeAxis) H.fderiv

theorem Contact.comp (h : Contact n f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {F : V → W} (hF : ∀ z, ContDiffAt ℝ ∞ F (f z))
    (hG : ∀ z, ContDiffAt ℝ ∞ F (g z)) :
    Contact n (fun z => F (f z)) (fun z => F (g z)) := by
  induction n generalizing V with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    intro i hi x
    cases i with
    | zero => exact congrArg F (h 0 (Nat.zero_lt_succ n) x)
    | succ i =>
      have h₀ : Contact n f g := fun k hk => h k (Nat.lt_succ_of_lt hk)
      have h₁ : Contact n (dt f) (dt g) := fun k hk => h (k+1) (Nat.succ_lt_succ hk)
      have P := h₀.pair h₁ hf hg (smooth_dt hf) (smooth_dt hg)
      simp only [D,dt_comp hf hF,dt_comp hg hG]
      exact ih P (hf.prodMk (smooth_dt hf)) (hg.prodMk (smooth_dt hg))
        (F := tangent F) (fun z => tangent_smooth (hF z)) (fun z => tangent_smooth (hG z))
        i (Nat.lt_of_succ_lt_succ hi) x

#print axioms Contact.pair
#print axioms Contact.comp
end EMKG.Full.Geometry.Charged.Jets
