import TorusCoherence
import WeightedBand

/-! Canonical Fourier coefficients of a real vector source. The chosen
spectrum depends only on the source at the given state. Its bounds hold
simultaneously for all pairs and all finite frequency bands. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open Series
variable {α ι : Type} [Fintype α] {s : ℕ} {δ : ι → ι → ℝ}
  {H : Type} [NormedAddCommGroup H] {v : Freq → H} {A : ℝ}

theorem cap_lower (h : Cap (s+1) v A) : Cap s v A := by
  refine ⟨h.1,fun Ω => le_trans ?_ (h.2 Ω)⟩
  refine Finset.sum_le_sum fun n _ => ?_
  have hw : wt s n ≤ wt (s+1) n := by
    unfold wt
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_succ s)
  exact pow_le_pow_left₀ (mul_nonneg (wt_pos s n).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) 2

theorem band_size (h : Cap s v A) (m : ℕ) :
    Size s (mode m) (fun j => ‖v (mode m j)‖) A := by
  have b := h.2 (Finset.univ.image (mode m))
  unfold Budget at b
  rw [Finset.sum_image (mode_inj m).injOn] at b
  exact b

theorem band_size_lower (h : Cap (s+1) v A) (m : ℕ) :
    Size s (mode m) (fun j => ‖v (mode m j)‖) A := band_size (cap_lower h) m

theorem fibre_cap {a : Freq → Fibre α} {B : α → ℝ}
    (h : ∀ i, Cap s (fun n => a n i) (B i)) :
    Cap s a (∑ i, B i) := by
  refine ⟨Finset.sum_nonneg fun i _ => (h i).1,fun Ω => ?_⟩
  unfold Budget
  simp only [mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (h i).1)
  exact Finset.sum_le_sum fun i _ => by simpa only [Budget,mul_pow] using (h i).2 Ω

def sourceCoeff (g : Spatial → ℝ) (n : Freq) :=
  mFourierCoeff (fun x : Point => (g (unwrap x):ℂ)) n

theorem sourceCoeff_eq {a : Freq → ℂ} {g : Spatial → ℝ} (hs : 4 ≤ s)
    (h : Cap s a A) (hg : ∀ x, Series.synth a x = g x) :
    sourceCoeff g = a := by
  obtain ⟨C,_,m⟩ := moment_exists
  have ha : Summable (fun n => ‖a n‖) := by
    simpa only [norm_smul,Series.phase,Complex.norm_exp_ofReal_mul_I,one_mul] using
      (h.absolute m hs 0).1
  have eq : (fun x : Point => (g (unwrap x):ℂ)) = ⇑(kernel a) :=
    funext fun x => ((kernel_unwrap ha x).trans (hg _)).symm
  funext n
  rw [sourceCoeff,eq,kernel_coeff ha]

theorem scalar_source {g : ι → Spatial → ℝ} (hs : 4 ≤ s) (h : Controlled s δ g) :
    ∃ B E, 0 ≤ B ∧ 0 ≤ E ∧ (∀ t, Cap s (sourceCoeff (g t)) B) ∧
      (∀ t u, Cap s (sourceCoeff (g t)-sourceCoeff (g u)) (E*δ t u)) ∧
      ∀ t x, Series.synth (sourceCoeff (g t)) x = g t x := by
  obtain ⟨B,E,hb,he,pair⟩ := h
  refine ⟨B,E,hb,he,fun t => ?_,fun t u => ?_,fun t x => ?_⟩
  · obtain ⟨_,_,et,_,ht,_⟩ := pair t t
    rw [sourceCoeff_eq hs ht et]
    exact ht
  · obtain ⟨_,_,et,eu,ht,hu,hd⟩ := pair t u
    rw [sourceCoeff_eq hs ht et,sourceCoeff_eq hs hu eu]
    exact hd
  · obtain ⟨_,_,et,_,ht,_⟩ := pair t t
    rw [sourceCoeff_eq hs ht et]
    exact et x

theorem source_spectrum {f : α → ι → Spatial → ℝ} (hs : 4 ≤ s)
    (hf : ∀ i, Controlled s δ (f i)) :
    ∃ A D, 0 ≤ A ∧ 0 ≤ D ∧ ∃ a : ι → Freq → Fibre α,
      (∀ t, Cap s (a t) A) ∧
      (∀ t u, Cap s (a t-a u) (D*δ t u)) ∧
      ∀ t i x, Series.synth (fun n => a t n i) x = f i t x := by
  choose B E hb he bd dh ev using fun i => scalar_source hs (hf i)
  let a := fun t n => WithLp.toLp 2 (fun i => sourceCoeff (f i t) n)
  refine ⟨∑ i, B i,∑ i, E i,Finset.sum_nonneg fun i _ => hb i,
    Finset.sum_nonneg fun i _ => he i,a,fun t => ?_,fun t u => ?_,fun t i => ev i t⟩
  · exact fibre_cap fun i => bd i t
  · rw [Finset.sum_mul]
    exact fibre_cap (B:=fun i => E i*δ t u) fun i => dh i t u

#print axioms cap_lower
#print axioms band_size
#print axioms band_size_lower
#print axioms fibre_cap
#print axioms sourceCoeff_eq
#print axioms scalar_source
#print axioms source_spectrum

end EMKG.Uniform.Torus
