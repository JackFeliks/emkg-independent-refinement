import TorusSource

/-! Taking the real part of a field acts on its Fourier spectrum by
averaging with its conjugate reflection. This preserves both bounds,
with the original constants, even for complex input spectra. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Series
open scoped ComplexConjugate

variable {α ι : Type} [Fintype α] {s : ℕ} {δ : ι → ι → ℝ}
  {A D : ℝ} {p q : Freq → ℂ}

def reflection (p : Freq → ℂ) (n : Freq) := conj (p (-n))

def realProjection (p : Freq → ℂ) := (1/2:ℝ) • (p + reflection p)

theorem reflection_cap (h : Cap s p A) : Cap s (reflection p) A := by
  refine ⟨h.1,fun Ω => ?_⟩
  have b := h.2 (Ω.image (Equiv.neg Freq))
  unfold Budget at *
  rw [Finset.sum_image (Equiv.neg Freq).injective.injOn] at b
  simpa only [reflection,wt,Complex.norm_conj,Equiv.neg_apply,norm_neg] using b

theorem reflection_synth (p : Freq → ℂ) (x : Spatial) :
    synth (reflection p) x = conj (synth p x) := by
  unfold synth
  rw [Complex.conj_tsum,← (Equiv.neg Freq).tsum_eq]
  refine tsum_congr fun n => ?_
  have eq : phase x (-n) = conj (phase x n) := by
    rw [← character,← character,mFourier_neg]
  simp only [reflection,smul_eq_mul,Equiv.neg_apply,neg_neg,eq,map_mul]

private theorem half_bound (h : Cap s p A) : Cap s ((1/2:ℝ) • p) (A/2) := by
  refine ⟨div_nonneg h.1 (by norm_num),fun Ω => ?_⟩
  unfold Budget
  rw [show (A/2)^2 = (1/2:ℝ)^2*A^2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 Ω) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact le_of_eq (by ring)

theorem realProjection_cap (h : Cap s p A) : Cap s (realProjection p) A :=
  (half_bound (h.add (reflection_cap h))).mono (le_of_eq (by ring))

theorem realProjection_sub (p q : Freq → ℂ) : realProjection p - realProjection q =
    realProjection (p-q) := by
  have eq : reflection (p-q) = reflection p - reflection q := by
    funext n
    simp [reflection]
  rw [realProjection,realProjection,realProjection,← smul_sub,eq,add_sub_add_comm]

theorem realProjection_synth (hs : 4 ≤ s) (h : Cap s p A) (x : Spatial) :
    synth (realProjection p) x = ((synth p x).re:ℂ) := by
  obtain ⟨C,_,m⟩ := moment_exists
  have eq : synth (p + reflection p) x = synth p x + synth (reflection p) x := by
    simp only [synth,Pi.add_apply,smul_add]
    exact (h.absolute m hs x).1.of_norm.tsum_add ((reflection_cap h).absolute m hs x).1.of_norm
  have half : synth (realProjection p) x = (1/2:ℝ) • synth (p+reflection p) x := by
    unfold synth
    rw [← tsum_const_smul'']
    exact tsum_congr fun n => smul_comm (phase x n) (1/2:ℝ) ((p+reflection p) n)
  rw [half,eq,reflection_synth,Complex.real_smul,Complex.re_eq_add_conj,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem component_cap {a : Freq → Fibre α} (h : Cap s a A) (i : α) :
    Cap s (fun n => a n i) A := by
  refine ⟨h.1,fun Ω => le_trans ?_ (h.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  exact pow_le_pow_left₀ (mul_nonneg (wt_pos s n).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (a n) i) (wt_pos s n).le) 2

theorem real_control {a : ι → Freq → Fibre α}
    (hs : 4 ≤ s) (ha : 0 ≤ A) (hd : 0 ≤ D) (size : ∀ t, Cap s (a t) A)
    (diff : ∀ t u, Cap s (a t-a u) (D * δ t u)) (i : α) :
    Controlled s δ (fun t x => (Series.synth (fun n => a t n i) x).re) := by
  let c := fun t n => a t n i
  have h (t : ι) : Cap s (c t) A := component_cap (size t) i
  refine Controlled.of_twin ha hd (fun t u => ⟨realProjection (c t),realProjection (c u),
    realProjection_synth hs (h t),realProjection_synth hs (h u),
    realProjection_cap (h t),realProjection_cap (h u),?_⟩)
  rw [realProjection_sub]
  exact realProjection_cap (component_cap (diff t u) i)

#print axioms reflection_cap
#print axioms reflection_synth
#print axioms realProjection_cap
#print axioms realProjection_sub
#print axioms realProjection_synth
#print axioms component_cap
#print axioms real_control

end EMKG.Uniform.Torus
