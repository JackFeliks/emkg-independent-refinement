import Galerkin
import TubeLimit

/-! Conditional transfer for a fixed Galerkin flow. The trial space,
mass, vector field and weaker norm map are prescribed at every cutoff.
The observation and profile requirements remain explicit hypotheses. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α D : Type} [Fintype α]

def Readout (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ t H r : ℝ)
    (f : Fields) (K : Set D) (Z : D × ProfilePoint → Jet)
    (V : D × ProfilePoint → CanonicalPoint) (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (N m : ℕ) (k : ℝ) (y : ℕ → Family.SpaceN α m) : Prop :=
  ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (O : Window X m) (I : Window Y m)
    (ℓ : Family.SpaceN α m →ₗ[ℝ] X) (p : Family.SpaceN α m →ₗ[ℝ] Y) (G : Y → X)
    (L : X →ₗ[ℝ] Spatial → CanonicalPoint),
    (∀ v, ‖ℓ v‖ ≤ ‖v‖) ∧
    (∀ n, spacing n ≤ 1 → ∀ i v, ‖J (moves n) (spacing n) i (sliceSampler n (L v))‖ ≤ H*‖v‖) ∧
    (∀ j ≤ N, ∃ v, L v = canonicalSlice f (j*k) ∧ ℓ (y j) = O.op v ∧ O.Moment H v) ∧
    (∀ j < N, ∀ w, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (t₀ : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ t₀ ∈ Icc 0 t ∧ L (ℓ w) = canonicalSlice g t₀ ∧
        L (G (p w)) = canonicalSlice (asFields (euler (continuumFlux κ e μ g))) t₀ ∧
        ℓ (Family.flow b κ e μ (s+2) w) = O.op (G (I.op (p w))) ∧
        I.Moment H (p w) ∧ O.Moment H (G (I.op (p w))) ∧
        ‖G (I.op (p w)) - G (p w)‖ ≤ H*‖I.op (p w) - p w‖)

theorem Readout.toTube {b : Module.Basis α ℝ State} {s : ℕ} {κ e μ t H c C a A r : ℝ}
    {f : Fields} {K : Set D} {Z : D × ProfilePoint → Jet}
    {V : D × ProfilePoint → CanonicalPoint} {R : ℝ × (D × ProfilePoint) → CanonicalPoint}
    {N m : ℕ} {k : ℝ} {y : ℕ → Family.SpaceN α m}
    (h : Readout b s κ e μ t H r f K Z V R N m k y)
    (fp : HasBallFP (Family.SpaceN α m))
    (tube : TimeRef.Tube (Family.flow b κ e μ (s+2)) (Family.mass b κ e μ (s+2))
      (Family.weaken α m) y N k c C a A r) :
    TubeData κ e μ t H c C a A r f K Z V R N m k := by
  obtain ⟨X,Y,_,_,_,_,O,I,ℓ,p,G,L,obs⟩ := h
  exact ⟨Family.SpaceN α m,Family.SpaceN α m,X,Y,_,_,_,_,_,_,_,_,Family.flow b κ e μ (s+2),
    Family.mass b κ e μ (s+2),Family.weaken α m,y,O,I,ℓ,p,G,L,fp,tube,obs⟩

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem galerkin_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region) (κ e μ t H B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hb : 1 ≤ H) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (K : Set D) (kc : IsCompact K) (kv : Convex ℝ K)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (hz : ∀ p ∈ K ×ˢ slabBox t 1, ContDiffAt ℝ 1 Z p)
    (hd : ∀ p ∈ K ×ˢ slabBox t 1, Domain (Z p))
    (hv : ContDiffOn ℝ 1 V (K ×ˢ slabBox t 1))
    (hr : ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ (K ×ˢ slabBox t 1), ContDiffAt ℝ 3 R z)
    (m₀ : ℕ) (δ₀ : ℝ) (pd : 0 < δ₀)
    (supply : ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ₀ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 →
      ∃ y : ℕ → Family.SpaceN α m, HasBallFP (Family.SpaceN α m) ∧
        TimeRef.Tube (Family.flow b κ e μ (s+2)) (Family.mass b κ e μ (s+2))
          (Family.weaken α m) y N k c C a A r ∧
        Readout b s κ e μ t H r f K Z V R N m k y) :
    Rate U κ e μ t B f := by
  refine tube_limit U κ e μ t H B c C a A r hκ he hp ht hb hB hc hC ha hA hs split fp
    f hf pf ui K kc kv Z V R hz hd hv hr m₀ δ₀ pd ?_
  intro N k hk sk time m hm kt
  obtain ⟨y,tfp,tube,obs⟩ := supply N k hk sk time m hm kt
  exact obs.toTube tfp tube

#print axioms Readout
#print axioms Readout.toTube
#print axioms galerkin_limit
end EMKG.Full.PositiveStep
