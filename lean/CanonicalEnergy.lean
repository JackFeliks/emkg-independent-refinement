import SymbolKernel
import WeightedBand
import AmbientConvolution

/-! A physical input on the full sequence space. The same kernels give
the energy metric, field, full coefficient product and all finite
compressions. No assumption on a compressed product or filter error. -/
noncomputable section
namespace EMKG.Uniform.Projection
open Finset TimeRef Full Relative MeasureTheory
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {s m : ℕ} {C b L : ℝ}

open scoped Classical in
def multiplier (M : Kernel H) : Ambient H →L[ℝ] Ambient H :=
  if h : Summable (fun n => ‖M n‖) then Classical.choose (convolution M h) else 0

theorem multiplier_spec (M : Kernel H) (mom : Moment C) (hs : 4 ≤ s) (hb : 0 ≤ b)
    (am : ∀ Ω, Budget s Ω (fun n => ‖M n‖) b) :
    ‖multiplier M‖ ≤ C*b ∧ Acts M (multiplier M) := by
  have bound (Ω : Finset Freq) : (∑ n ∈ Ω, ‖M n‖) ≤ C*b := by
    refine le_trans (sum_le_sum ?_) (mom s hs Ω _ b hb (am Ω))
    intro n _
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg n))
  have h := summable_of_sum_le (fun n => norm_nonneg (M n)) bound
  rw [multiplier,dif_pos h]
  have ok := Classical.choose_spec (convolution M h)
  exact ⟨ok.1.trans (h.tsum_le_of_sum_le bound),ok.2⟩

structure Data (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s : ℕ) (C b L : ℝ) where
  R : H →L[ℝ] H
  M : Kernel H
  β : Coeff H
  cap : ∀ v, ‖R v‖ ≤ ‖v‖
  skew : ∀ u v, inner ℝ (R u) v = -inner ℝ u (R v)
  commM : ∀ n v, R (M n v) = M n (R v)
  commB : ∀ a n v, R (β a n v) = β a n (R v)
  hb : 0 ≤ b
  le : b ≤ L
  coeff : C*b ≤ L
  inc : gain C s * b * b ≤ L
  sobM : ∀ W, Budget s W (fun n => ‖M n‖) b
  sobB : ∀ a W, Budget s W (fun n => ‖β a n‖) b
  κ : ℝ
  e : ℝ
  μ : ℝ
  hκ : κ ≠ 0
  X : Type
  [meas : MeasurableSpace X]
  ν : Measure X
  j : X → OJet
  hp : ∀ᵐ r ∂ν, (Physical.q (j r).1.1).PosDef
  hn : ∀ᵐ r ∂ν, 0 < Physical.N (j r).1.1
  eval : Ambient H → X → CoupledSymbol.State
  metric : ∀ u v, inner ℝ u (multiplier M v) =
    ∫ r, CoupledSymbol.S κ e μ (j r) (eval u r) (eval v r) ∂ν
  field : ∀ a v, ∀ᵐ r ∂ν, eval (multiplier (β a) v) r =
    CoupledSymbol.B κ e μ (j r) (MatterSymbol.axis a) (eval v r)

def Data.physical (q : Data H s C b L) (hs : 4 ≤ s) (mom : Moment C) (hm : 0 < (m:ℝ)) :
    PhysicalCore (Band m) H (Ambient H) s m C L := by
  letI := q.meas
  have a := (multiplier_spec q.M mom hs q.hb q.sobM).2
  have t := fun i => multiplier_spec (q.β i) mom hs q.hb (q.sobB i)
  have f := fun i => compose_sum mom hs q.hb q.sobM (q.sobB i)
  refine ⟨mode m,differences m,extend (mode m),restrict (mode m),J (mode m) (taper m),
    multiplier q.M,fun i => multiplier (q.β i),D (mode m) q.R,q.R,
    fun i => compose q.M (q.β i),out,taper m,q.M,mode_inj m,covers m,fun i => i.property,
    incl _ (mode_inj m),fun i => (t i).1.trans q.coeff,adj (mode m),
    q.κ,q.e,q.μ,q.hκ,q.X,q.ν,q.j,q.hp,q.hn,q.eval,q.metric,q.field,q.cap,
    fun i => compose_linear q.R q.commM (q.commB i) (f i),q.skew,diag _ _,?_,?_,
    taper_lip m,iso,lift_J _ (mode_inj m) _ (outside hm),cut _ _,
    a.columns.finite (mode m),b,q.hb,q.le,q.inc,q.β,q.sobM,q.sobB,f⟩
  · intro i z l
    exact (compose_columns a (t i).2.columns (f i)).finite (mode m) z (mode m l)
  · intro n
    rw [abs_of_nonneg (taper_range m n).1]
    exact (taper_range m n).2

#print axioms multiplier_spec
#print axioms Data.physical
end EMKG.Uniform.Projection
