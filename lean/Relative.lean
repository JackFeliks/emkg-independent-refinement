import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local-to-global relative Hamiltonian estimate. The local density is
independent of grid size. A mesh coordinate may be one of its arguments.
The linear extraction J contains all incidences; its operator norm is never
used. The relative Hamiltonian is signed. This lemma by itself cannot give
a coercive estimate for gravitational error. -/
noncomputable section
namespace EMKG.Relative
open Set Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def grad (f : E → ℝ) := fderiv ℝ f
def hess (f : E → ℝ) := fderiv ℝ (grad f)
def rel (f : E → ℝ) (u v : E) := f u - f v - grad f v (u-v)
def rem (f : E → ℝ) (u v : E) := grad f u - grad f v - hess f v (u-v)

structure Control (f : E → ℝ) (S : Set E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ v ∈ S, ContDiffAt ℝ 3 f v
  lip : ∀ u ∈ S, ∀ v ∈ S, ‖grad f u - grad f v‖ ≤ C*‖u-v‖
  quad : ∀ u ∈ S, ∀ v ∈ S, ‖rem f u v‖ ≤ C*‖u-v‖^2
  size : ∀ u ∈ S, ∀ v ∈ S, |rel f u v| ≤ C*‖u-v‖^2

theorem compact_control (f : E → ℝ) (S : Set E) (hc : IsCompact S)
    (hv : Convex ℝ S) (hs : ∀ x ∈ S, ContDiffAt ℝ 3 f x) :
    ∃ C : ℝ, Control f S C := by
  have g : ∀ x ∈ S, ContDiffAt ℝ 2 (grad f) x := fun x hx =>
    (hs x hx).fderiv_right (by norm_num)
  have h : ∀ x ∈ S, ContDiffAt ℝ 1 (hess f) x := fun x hx =>
    (g x hx).fderiv_right (by norm_num)
  obtain ⟨L,hL⟩ := ContDiffOn.exists_lipschitzOnWith
    (show ContDiffOn ℝ 2 (grad f) S from fun x hx => (g x hx).contDiffWithinAt)
    (by norm_num) hv hc
  obtain ⟨K,hK⟩ := ContDiffOn.exists_lipschitzOnWith
    (show ContDiffOn ℝ 1 (hess f) S from fun x hx => (h x hx).contDiffWithinAt)
    one_ne_zero hv hc
  let C := (L : ℝ) + (K : ℝ)
  have hl (u : E) (hu : u ∈ S) (v : E) (hvs : v ∈ S) :
      ‖grad f u - grad f v‖ ≤ C*‖u-v‖ :=
    (hL.norm_sub_le hu hvs).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right K.coe_nonneg) (norm_nonneg _))
  refine ⟨C, by unfold C; positivity, hs, hl, ?_, ?_⟩
  · intro u hu v hvs
    have sub := hv.segment_subset hvs hu
    have hd (z : E) (hz : z ∈ segment ℝ v u) :
        ‖fderiv ℝ (grad f) z - hess f v‖ ≤ C*‖u-v‖ :=
      (hK.norm_sub_le (sub hz) hvs).trans (mul_le_mul
        (le_add_of_nonneg_left L.coe_nonneg) (norm_sub_le_of_mem_segment hz)
        (norm_nonneg _) (by unfold C; positivity))
    rw [sq, ← mul_assoc]
    exact (convex_segment v u).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (g z (sub hz)).differentiableAt (by norm_num)) hd
      (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  · intro u hu v hvs
    have sub := hv.segment_subset hvs hu
    have hd (z : E) (hz : z ∈ segment ℝ v u) :
        ‖fderiv ℝ f z - grad f v‖ ≤ C*‖u-v‖ :=
      (hl z (sub hz) v hvs).trans (mul_le_mul_of_nonneg_left
        (norm_sub_le_of_mem_segment hz) (by unfold C; positivity))
    rw [sq, ← mul_assoc, ← Real.norm_eq_abs]
    exact (convex_segment v u).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (hs z (sub hz)).differentiableAt (by norm_num)) hd
      (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)

theorem rel_deriv (f : E → ℝ) {u v : ℝ → E} {t : ℝ} {a b : E}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t)
    (su : ContDiffAt ℝ 3 f (u t)) (sv : ContDiffAt ℝ 3 f (v t)) :
    HasDerivAt (fun s => rel f (u s) (v s))
      ((grad f (u t) - grad f (v t)) a - hess f (v t) (u t-v t) b) t := by
  have hf := (su.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hu
  have hg := (sv.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hv
  have h₂ : ContDiffAt ℝ 2 (grad f) (v t) := sv.fderiv_right (by norm_num)
  have hG := (h₂.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hv
  have hz := (hf.fun_sub hg).fun_sub (hG.clm_apply (hu.fun_sub hv))
  have sym : hess f (v t) b (u t-v t) = hess f (v t) (u t-v t) b :=
    (sv.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _
  convert hz using 1 <;> try rfl
  simp only [sub_apply, Function.comp_apply, map_sub,
    ← show hess f (v t) = fderiv ℝ (grad f) (v t) from rfl, sym]
  unfold grad
  ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : Type*} [Fintype ι] (f : E → ℝ) (o : E) (J : ι → P →L[ℝ] E)

def slots (x : P) (i : ι) := o + J i x
def energy (x : P) := ∑ i, f (slots o J x i)
def relative (x y : P) := ∑ i, rel f (slots o J x i) (slots o J y i)
def work (x w : P) := ∑ i, grad f (slots o J x i) (J i w)
def mass (x : P) := ∑ i, ‖J i x‖ ^ 2
def power (x y d b : P) :=
  ∑ i, (rem f (slots o J x i) (slots o J y i) (J i d) -
    (grad f (slots o J x i) - grad f (slots o J y i)) (J i (d-b)))

def Canonical (H : P → ℝ) (Ω : P → P → ℝ) (x a : P) : Prop :=
  ∀ w, HasDerivAt (fun s : ℝ => H (x+s • w)) (Ω a w) 0

variable {Ω : P → P → ℝ} {S : Set E} {C : ℝ}

theorem energy_d {u : ℝ → P} {t : ℝ} {a : P}
    (hu : HasDerivAt u a t) (ctrl : Control f S C)
    (hx : ∀ i, slots o J (u t) i ∈ S) :
    HasDerivAt (fun s => energy f o J (u s)) (work f o J (u t) a) t := by
  apply HasDerivAt.fun_sum
  intro i _
  exact ((ctrl.smooth _ (hx i)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (((J i).hasFDerivAt.comp_hasDerivAt t hu).const_add o)

theorem canonical_work {x a : P} (ctrl : Control f S C)
    (hx : ∀ i, slots o J x i ∈ S) (ha : Canonical (energy f o J) Ω x a) (w : P) :
    work f o J x w = Ω a w := by
  have ht : HasDerivAt (fun s : ℝ => x+s • w) w 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x)
  have he := energy_d f o J ht ctrl (by simpa using hx)
  simpa using! he.unique (ha w)

theorem conserved {u : ℝ → P} {t : ℝ} {a : P} (hu : HasDerivAt u a t)
    (ctrl : Control f S C) (hx : ∀ i, slots o J (u t) i ∈ S)
    (ha : Canonical (energy f o J) Ω (u t) a) (sk : ∀ x y, Ω x y = -Ω y x) :
    HasDerivAt (fun s => energy f o J (u s)) 0 t := by
  have hz := energy_d f o J hu ctrl hx
  rwa [canonical_work f o J ctrl hx ha, show Ω a a = 0 by linarith [sk a a]] at hz

theorem relative_d {u v : ℝ → P} {t : ℝ} {a b d : P}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v d t)
    (ctrl : Control f S C) (hx : ∀ i, slots o J (u t) i ∈ S)
    (hy : ∀ i, slots o J (v t) i ∈ S)
    (ha : Canonical (energy f o J) Ω (u t) a)
    (hb : Canonical (energy f o J) Ω (v t) b) (sk : ∀ x y, Ω x y = -Ω y x) :
    HasDerivAt (fun s => relative f o J (u s) (v s)) (power f o J (u t) (v t) d b) t := by
  have H (i : ι) (_ : i ∈ (univ : Finset ι)) :=
    rel_deriv f (((J i).hasFDerivAt.comp_hasDerivAt t hu).const_add o)
      (((J i).hasFDerivAt.comp_hasDerivAt t hv).const_add o)
      (ctrl.smooth _ (hx i)) (ctrl.smooth _ (hy i))
  have hz := HasDerivAt.fun_sum H
  have canc : work f o J (u t) a - work f o J (v t) a -
      (work f o J (u t) b - work f o J (v t) b) = 0 := by
    simp only [canonical_work f o J ctrl hx ha, canonical_work f o J ctrl hy hb]
    linarith [sk a a, sk b a, sk b b]
  convert hz using 1 <;> try rfl
  unfold work at canc
  simp only [power, rem, slots, Function.comp_apply, sub_apply, map_sub,
    Finset.sum_sub_distrib] at canc ⊢
  linarith

theorem size_bound {x y : P} (ctrl : Control f S C)
    (hx : ∀ i, slots o J x i ∈ S) (hy : ∀ i, slots o J y i ∈ S) :
    |relative f o J x y| ≤ C * mass J (x-y) := by
  unfold relative mass
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa only [slots, add_sub_add_left_eq_sub, map_sub] using ctrl.size _ (hx i) _ (hy i)


theorem power_bound {x y d b : P} {B : ℝ} (ctrl : Control f S C)
    (hx : ∀ i, slots o J x i ∈ S) (hy : ∀ i, slots o J y i ∈ S)
    (hd : ∀ i, ‖J i d‖ ≤ B) :
    |power f o J x y d b| ≤ C * ((B+1)*mass J (x-y) + mass J (d-b)) := by
  unfold power mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h₁ := ctrl.quad _ (hx i) _ (hy i)
  have h₂ := ctrl.lip _ (hx i) _ (hy i)
  have he : slots o J x i - slots o J y i = J i (x-y) := by
    simp only [slots, add_sub_add_left_eq_sub, map_sub]
  rw [he] at h₁ h₂
  have hc := ctrl.nonneg
  refine (abs_sub _ _).trans ?_
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  calc
    _ ≤ (C * ‖J i (x-y)‖^2) * B + (C * ‖J i (x-y)‖) * ‖J i (d-b)‖ :=
      add_le_add (((rem f _ _).le_opNorm _).trans
        (mul_le_mul h₁ (hd i) (norm_nonneg _) (by positivity)))
        (((grad f _ - grad f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
    _ ≤ _ := by
      have hyoung : ‖J i (x-y)‖ * ‖J i (d-b)‖ ≤ ‖J i (x-y)‖^2 + ‖J i (d-b)‖^2 := by
        nlinarith [sq_nonneg (‖J i (x-y)‖ - ‖J i (d-b)‖)]
      linarith [mul_le_mul_of_nonneg_left hyoung hc]

end EMKG.Relative
