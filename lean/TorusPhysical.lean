import MatrixSpectrum
import TorusDerivative
import CanonicalEnergy

/-! A real doubled representation of complex Fourier data. The two
channels share the same scalar multiplier without requiring any symmetry
of the input Fourier coefficients. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

variable {α : Type} [Fintype α] {s : ℕ} {A C : ℝ}
  {a : α → α → Freq → ℂ} {f : α → α → Spatial → ℝ}

def rotation (α : Type) [Fintype α] : Fibre α →L[ℝ] Fibre α :=
  Complex.I • (ContinuousLinearMap.id ℝ (Fibre α))

theorem rotation_apply (z : Fibre α) (i : α) : rotation α z i = Complex.I * z i := rfl

theorem rotation_cap (v : Fibre α) : ‖rotation α v‖ ≤ ‖v‖ := by
  change ‖Complex.I • v‖ ≤ ‖v‖
  simp only [norm_smul,Complex.norm_I,one_mul,le_refl]

private theorem split_inner (z w : ℂ) : inner ℝ z w = z.re*w.re + z.im*w.im := by
  change (w * star z).re = _
  simp [Complex.mul_re]
  ring

theorem rotation_skew (u v : Fibre α) :
    inner ℝ (rotation α u) v = -inner ℝ u (rotation α v) := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [split_inner,rotation_apply,Complex.I_mul_re,Complex.I_mul_im]
  ring

theorem rotation_comm (a : α → α → Freq → ℂ) (n : Freq) (v : Fibre α) :
    rotation α (op a n v) = op a n (rotation α v) := by
  ext1 i
  rw [rotation_apply,op_apply,op_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [rotation_apply,mul_left_comm]

def part (u : Ambient (Fibre α)) (x : Point) (b : Bool) (i : α) : ℝ :=
  if b then (field u i x).im else (field u i x).re

theorem Realizes.action (h : Realizes s f a A) (hs : 4 ≤ s) (mom : Moment C)
    (v : Ambient (Fibre α)) :
    ∀ᵐ x ∂μ, ∀ b i, part (multiplier (op a) v) x b i =
      ∑ j, f i j (unwrap x) * part v x b j := by
  have act := (multiplier_spec (op a) mom hs h.1.1 h.1.2).2
  have ht := vector_action (A:=fun n i j => a i j n) h.2.1 (op_apply a) (act v)
  filter_upwards [ht] with x hx
  intro b i
  have eq (j : α) : kernel (a i j) x = f i j (unwrap x) :=
    (kernel_unwrap (h.2.1 i j) x).trans (h.2.2 i j _)
  cases b <;> simp [part,hx,eq,Complex.re_sum,Complex.im_sum]

theorem Realizes.product_action (h : Realizes s f a A) (hs : 4 ≤ s) (mom : Moment C)
    (v : Ambient (Fibre α)) :
    ∀ᵐ xb : Point × Bool ∂(μ.prod Measure.count), ∀ i,
      part (multiplier (op a) v) xb.1 xb.2 i = ∑ j, f i j (unwrap xb.1) * part v xb.1 xb.2 j := by
  have hfst : ∀ᵐ xb : Point × Bool ∂(μ.prod Measure.count), ∀ b i,
      part (multiplier (op a) v) xb.1 b i = ∑ j, f i j (unwrap xb.1) * part v xb.1 b j :=
    Measure.quasiMeasurePreserving_fst.ae (h.action hs mom v)
  exact hfst.mono fun xb hx => hx xb.2

theorem part_mem (u : Ambient (Fibre α)) (i : α) :
    MemLp (fun xb : Point × Bool => part u xb.1 xb.2 i) 2 (μ.prod Measure.count) := by
  classical
  let S := {xb : Point × Bool | xb.2 = true}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_snd measurable_const
  have hf := (Lp.memLp (field u i)).comp_fst (Measure.count : Measure Bool)
  have eq : (fun xb : Point × Bool => part u xb.1 xb.2 i) =
      S.piecewise (fun xb => (field u i xb.1).im) (fun xb => (field u i xb.1).re) := by
    funext xb
    simp [part,Set.piecewise,S]
  rw [eq]
  exact MemLp.piecewise (s:=S) hS (hf.im.mono_measure Measure.restrict_le_self)
    (hf.re.mono_measure Measure.restrict_le_self)

theorem part_sum (u v : Ambient (Fibre α)) :
    Integrable (fun xb : Point × Bool => ∑ i, part u xb.1 xb.2 i * part v xb.1 xb.2 i)
      (μ.prod Measure.count) :=
  integrable_finsetSum _ fun i _ => (part_mem u i).integrable_mul (part_mem v i)

theorem part_inner (u v : Ambient (Fibre α)) :
    inner ℝ u v = ∫ xb : Point × Bool, ∑ i, part u xb.1 xb.2 i * part v xb.1 xb.2 i
      ∂(μ.prod Measure.count) := by
  rw [vector_inner,integral_prod _ (part_sum u v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_count,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split_inner,Fintype.sum_bool]
  simp [part,add_comm]

theorem Realizes.pair (h : Realizes s f a A) (hs : 4 ≤ s) (mom : Moment C)
    (u v : Ambient (Fibre α)) :
    inner ℝ u (multiplier (op a) v) =
      ∫ xb : Point × Bool, ∑ i, ∑ j, f i j (unwrap xb.1) * part u xb.1 xb.2 i *
        part v xb.1 xb.2 j ∂(μ.prod Measure.count) := by
  rw [part_inner]
  apply integral_congr_ae
  filter_upwards [h.product_action hs mom v] with xb hx
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

#print axioms rotation_apply
#print axioms rotation_cap
#print axioms rotation_skew
#print axioms rotation_comm
#print axioms Realizes.action
#print axioms Realizes.product_action
#print axioms part_mem
#print axioms part_sum
#print axioms part_inner
#print axioms Realizes.pair

end EMKG.Uniform.Torus
