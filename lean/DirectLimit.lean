import ActualLimit
import DirectTest
import DirectRead
import ShiftSize
import ShiftGravity

/-! No common compact family of stage profiles. One uniform bound on the
second signed length derivative, with its spatial Lipschitz constant,
is requested solely for midpoint stages of actual auxiliary solutions. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
open scoped Real
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α : Type} [Fintype α]

open Family

theorem band_readout (b : Module.Basis α ℝ State) (s : ℕ) (ord : 4 ≤ s)
    (κ : ℝ) (U : Region) {D : Sets α} (d : Family.Domain D b (s+2) lattice) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m n : ℕ) (w : SpaceN α m), w ∈ D m →
      Inside (moves n) (spacing n) U (samplePoly b (s+2) n w) →
      ReferenceBounds (moves n) (2*spacing n)⁻¹
        (readout (moves n) (spacing n) κ (fun _ => samplePoly b (s+2) n w) 0) L := by
  obtain ⟨L,hL,read⟩ := region_read κ U
  have sc : 1 ≤ samplingScale := (Classical.choose_spec fourier_embedding).1
  have pos := d.pos
  refine ⟨L*(2*(samplingScale*((2*‖realSample b‖)*d.B))),by positivity,?_⟩
  intro m n w hw inside
  apply read n _ _ inside
  intro i x
  have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
  obtain ⟨v,hv,eq⟩ := shift_size b (s+1) w i (spacing n) hh
  rw [shift_gravity b (s+1) n v w i eq x]
  have ob := sampler_estimate (show 4 ≤ s+1 by omega) (by positivity)
    (poly_fourier_size b (s+1) v) n x
  let z := J (moves n) (spacing n) x (samplePoly b (s+1) n v)
  have size := hv.trans (mul_le_mul_of_nonneg_left (d.bounded m w hw) hh.le)
  refine ((norm_fst_le z.2).trans (norm_snd_le z)).trans (ob.trans ?_)
  rw [show 2*(samplingScale*((2*‖realSample b‖)*d.B))*spacing n =
    2*(samplingScale*((2*‖realSample b‖)*(spacing n*d.B))) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left size (by positivity)) (by positivity)) (by positivity)

theorem direct_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f)
    (length : ∀ R : ℝ, 0 ≤ R → ∃ (P δ : ℝ) (m₀ : ℕ), 0 ≤ P ∧ 0 < δ ∧
      ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ w, Reached b s κ e μ f R k N m w →
      ResidualBound κ e μ t P (GravityEquation.fields (freeze (poly b (s+2) w)))) :
    Rate U κ e μ t B f := by
  apply actual_limit b s U κ e μ t B hκ he hp ht hB ord split fp f hf pf ui law a
  intro R hR
  obtain ⟨D,W,d,_,_,r,_,_,_,hr,_,_,_,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨_,Q,_,hQ,_,_,stages⟩ := observation_bounds b κ e μ t s d ord hκ f hf pf
  obtain ⟨V,hV,speed⟩ := direct_speed b κ e μ s d ord hκ
  obtain ⟨L,hL,read⟩ := band_readout b s ord κ U d
  obtain ⟨P,δ,m₀,hP,hδ,tests⟩ := length R hR
  obtain ⟨δ₁,hδ₁,small⟩ := close_window hR hr
  refine ⟨L+V+Q,2*P+Q,min δ δ₁,m₀,by positivity,lt_min hδ hδ₁,?_⟩
  intro N k hk sk time m hm kt w stage n one space inside
  have pm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le m₀).trans_lt hm
  have length₀ := tests N k hk (le_min_iff.mp sk).1 time m hm kt w stage
  obtain ⟨x,_,_,valid,close,i,hi,rfl⟩ := stage
  have hw := (valid.2 i hi).1
  have hd : avg (x i) (x (i+1)) ∈ D m := by
    have near := (avg_near_path hi close).trans (small k hk (le_min_iff.mp sk).2)
    simpa only [add_sub_cancel] using (ref pm hk time kt).strong i hi _ near
  obtain ⟨_,⟨p⟩⟩ := d.build κ e μ
  exact direct_test b κ e μ t L P Q V s n m _ hκ he hL hP hQ hV
    ((mul_nonneg (Nat.cast_nonneg _) hk.le).trans time) one space hw
    (p.chart.pos (ix _ hd)) (p.chart.lapse (ix _ hd)) (read m n _ hd inside)
    length₀ (stages n m pm _ hw hd) (speed n m _ hw hd)

#print axioms band_readout
#print axioms direct_limit
end EMKG.Full.PositiveStep
