import HamiltonianFamily
import MatterRestriction

/-! A class of expressions closed under arbitrary fixed directional
derivatives on the regular chart. Its generators carry a uniform two-point
Fourier certificate. Differentiation never acts on a norm inequality. -/
noncomputable section
namespace EMKG.Uniform.Variation
open Full Physical Relative Full.MatterSymbol Series Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {ι : Type} {δ : ι → ι → ℝ} {s : ℕ} {j : ι → Spatial → OJet}

def Bound (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet) (f : OJet → ℝ) :=
  Controlled s δ (fun t x => f (j t x))

inductive Gen (s : ℕ) {ι : Type} (δ : ι → ι → ℝ) (j : ι → Spatial → OJet) :
    (OJet → ℝ) → Prop
  | const (a : ℝ) : Gen s δ j (fun _ => a)
  | slot {f : OJet → ℝ} (h : Bound s δ j f)
      (lin : ∀ a v (t : ℝ), f (a + t • v) = f a + t * f v) : Gen s δ j f
  | plus {f g} : Gen s δ j f → Gen s δ j g → Gen s δ j (fun a => f a + g a)
  | prod {f g} : Gen s δ j f → Gen s δ j g → Gen s δ j (fun a => f a * g a)
  | recip {f} : Gen s δ j f → (∀ a, regular a → f a ≠ 0) →
      Bound s δ j (fun a => (f a)⁻¹) → Gen s δ j (fun a => (f a)⁻¹)
  | root {f} : Gen s δ j f → (∀ a, regular a → 0 < f a) →
      Bound s δ j (fun a => Real.sqrt (f a)) →
      Bound s δ j (fun a => (Real.sqrt (f a))⁻¹) → Gen s δ j (fun a => Real.sqrt (f a))
  | agree {f g} : Gen s δ j f → (∀ a, regular a → f a = g a) → Gen s δ j g

variable {f g : OJet → ℝ}

theorem Gen.bound (h : Gen s δ j f) (hs : 4 ≤ s) (hj : ∀ t x, regular (j t x)) :
    Bound s δ j f := by
  unfold Bound
  induction h with
  | const c => exact .const c
  | slot q _ => exact q
  | plus _ _ a b => exact a.add b hs
  | prod _ _ a b => exact a.mul b hs
  | recip _ _ h _ => exact h
  | root _ _ h _ _ => exact h
  | @agree a b _ eq ih =>
    have e : (fun t x => b (j t x)) = (fun t x => a (j t x)) :=
      funext fun t => funext fun x => (eq _ (hj t x)).symm
    rw [e]
    exact ih

theorem regular_near (a v : OJet) (ha : regular a) :
    ∀ᶠ t : ℝ in 𝓝 0, regular (a+t • v) := by
  have cfg : ContDiffAt ℝ 1 (fun t : ℝ => (a+t • v).1.1) 0 :=
    (show ContDiffAt ℝ 1 (fun t : ℝ => a+t • v) 0 by fun_prop).fst.fst
  have hd := (cd_det (M:=fun t : ℝ => q (a+t • v).1.1) (cd_q cfg)).continuousAt
  have hn := (cd_N cfg).continuousAt
  exact (hd.eventually (lt_mem_nhds (show 0 < (q (a+(0:ℝ) • v).1.1).det by simpa using ha.1))).and
    (hn.eventually (lt_mem_nhds (show 0 < N (a+(0:ℝ) • v).1.1 by simpa using ha.2)))

theorem Gen.direction (h : Gen s δ j f) (v : OJet) :
    ∃ d, Gen s δ j d ∧ ∀ a, regular a →
      HasDerivAt (fun t : ℝ => f (a+t • v)) (d a) 0 := by
  induction h with
  | const c => exact ⟨_,.const 0,fun _ _ => hasDerivAt_const _ c⟩
  | @slot f _ lin =>
    refine ⟨_,.const (f v),fun a _ => ?_⟩
    simp_rw [lin]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (f v)).const_add (f a)
  | plus _ _ ih ik =>
    obtain ⟨p,hp,dp⟩ := ih
    obtain ⟨q,hq,dq⟩ := ik
    exact ⟨_,.plus hp hq,fun a ha => (dp a ha).add (dq a ha)⟩
  | prod hf hg ih ik =>
    obtain ⟨p,hp,dp⟩ := ih
    obtain ⟨q,hq,dq⟩ := ik
    refine ⟨_,.plus (.prod hp hg) (.prod hf hq),fun a ha => ?_⟩
    simpa only [Pi.mul_def,zero_smul,add_zero] using (dp a ha).mul (dq a ha)
  | @recip f hf hn hb ih =>
    obtain ⟨p,hp,dp⟩ := ih
    have r := hf.recip hn hb
    refine ⟨_,.prod (.prod (.const (-1)) hp) (.prod r r),fun a ha => ?_⟩
    have hn' : f (a+(0:ℝ) • v) ≠ 0 := by simpa using hn a ha
    simpa only [Pi.inv_def,zero_smul,add_zero,neg_one_mul,div_eq_mul_inv,
      ← pow_two, inv_pow] using (dp a ha).inv hn'
  | @root f hf hn hb hi ih =>
    obtain ⟨p,hp,dp⟩ := ih
    have r := (hf.root hn hb hi).recip (fun a ha => (Real.sqrt_pos.mpr (hn a ha)).ne') hi
    refine ⟨_,.prod hp (.prod r (.const (2:ℝ)⁻¹)),fun a ha => ?_⟩
    have hn' : f (a+(0:ℝ) • v) ≠ 0 := by simpa using (hn a ha).ne'
    simpa only [zero_smul,add_zero,div_eq_mul_inv,mul_inv_rev] using (dp a ha).sqrt hn'
  | agree _ eq ih =>
    obtain ⟨p,hp,dp⟩ := ih
    refine ⟨_,hp,fun a ha => (dp a ha).congr_of_eventuallyEq ?_⟩
    filter_upwards [regular_near a v ha] with t ht
    exact (eq _ ht).symm

theorem Gen.variation (h : Gen s δ j f) (hf : ∀ a, regular a → ContDiffAt ℝ ∞ f a)
    (v : OJet) : Gen s δ j (fun a => grad f a v) := by
  obtain ⟨p,hp,d⟩ := h.direction v
  apply hp.agree
  intro a ha
  have line : HasDerivAt (fun t : ℝ => a+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add a
  have hh : ContDiffAt ℝ ∞ f ((fun t : ℝ => a+t • v) 0) := by simpa using hf a ha
  apply (d a ha).unique
  simpa only [zero_smul,add_zero,grad,Function.comp_def] using
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line

def iter (f : OJet → ℝ) : List OJet → OJet → ℝ
  | [] => f
  | v :: vs => iter (fun a => grad f a v) vs

theorem Gen.iterated (h : Gen s δ j f) (hf : ∀ a, regular a → ContDiffAt ℝ ∞ f a)
    (dirs : List OJet) : Gen s δ j (iter f dirs) := by
  induction dirs generalizing f with
  | nil => exact h
  | cons v vs ih =>
    refine ih (h.variation hf v) (fun a ha => ?_)
    exact ((hf a ha).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem Gen.second (h : Gen s δ j f) (hf : ∀ a, regular a → ContDiffAt ℝ ∞ f a)
    (u v : OJet) : Gen s δ j (fun a => hess f a u v) := by
  apply (h.iterated hf [v,u]).agree
  intro a ha
  have hg : ContDiffAt ℝ ∞ (grad f) a := (hf a ha).fderiv_right (by simp)
  have he := (hg.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v a (𝕜:=ℝ))
  change fderiv ℝ (fun x => grad f x v) a u = _
  rw [he.fderiv]
  simp [hess]

#print axioms Gen.bound
#print axioms regular_near
#print axioms Gen.direction
#print axioms Gen.variation
#print axioms Gen.iterated
#print axioms Gen.second
end EMKG.Uniform.Variation
