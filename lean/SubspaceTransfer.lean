import SubspaceNodes
import GalerkinTransfer

/-! Transfer for stages in the invariant subspace P. The ambient observation
maps require a physical profile only at compatible trial points. -/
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

def CompatibleReadout (b : Module.Basis α ℝ State) (s : ℕ) (κ e μ t H r : ℝ)
    (f : Fields) (K : Set D) (Z : D × ProfilePoint → Jet)
    (V : D × ProfilePoint → CanonicalPoint) (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (N m : ℕ) (k : ℝ) (y : ℕ → Family.SpaceN α m) (P : Submodule ℝ (Family.SpaceN α m)) : Prop :=
  ∃ (X Y : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
    (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y)
    (O : Window X m) (I : Window Y m)
    (ℓ : Family.SpaceN α m →ₗ[ℝ] X) (p : Family.SpaceN α m →ₗ[ℝ] Y) (G : Y → X)
    (L : X →ₗ[ℝ] Spatial → CanonicalPoint),
    (∀ v, ‖ℓ v‖ ≤ ‖v‖) ∧
    (∀ n, spacing n ≤ 1 → ∀ i v, ‖J (moves n) (spacing n) i (sliceSampler n (L v))‖ ≤ H*‖v‖) ∧
    (∀ j ≤ N, ∃ v, L v = canonicalSlice f (j*k) ∧ ℓ (y j) = O.op v ∧ O.Moment H v) ∧
    (∀ j < N, ∀ w ∈ P, ‖w-avg (y j) (y (j+1))‖ ≤ r →
      ∃ d ∈ K, ∃ (g : Fields) (t₀ : ℝ), RegularFields g ∧ PeriodicFields g ∧
        EncodesSlice κ e μ t Z V R d g ∧ t₀ ∈ Icc 0 t ∧ L (ℓ w) = canonicalSlice g t₀ ∧
        L (G (p w)) = canonicalSlice (asFields (euler (continuumFlux κ e μ g))) t₀ ∧
        ℓ (Family.flow b κ e μ (s+2) w) = O.op (G (I.op (p w))) ∧
        I.Moment H (p w) ∧ O.Moment H (G (I.op (p w))) ∧
        ‖G (I.op (p w)) - G (p w)‖ ≤ H*‖I.op (p w) - p w‖)

theorem CompatibleReadout.toTube {b : Module.Basis α ℝ State} {s : ℕ} {κ e μ t H c C a A r : ℝ}
    {f : Fields} {K : Set D} {Z : D × ProfilePoint → Jet}
    {V : D × ProfilePoint → CanonicalPoint} {R : ℝ × (D × ProfilePoint) → CanonicalPoint}
    {N m : ℕ} {k : ℝ} {y : ℕ → Family.SpaceN α m} {P : Submodule ℝ (Family.SpaceN α m)}
    (h : CompatibleReadout b s κ e μ t H r f K Z V R N m k y P)
    (fp : HasBallFP (Family.SpaceN α m))
    (tube : TimeRef.Tube (Family.flow b κ e μ (s+2)) (Family.mass b κ e μ (s+2))
      (Family.weaken α m) y N k c C a A r)
    (hy : ∀ i ≤ N, y i ∈ P) (tan : Tangent P (Family.flow b κ e μ (s+2)) y N r)
    (hr : 0 ≤ r) :
    TubeData κ e μ t H c C a A r f K Z V R N m k := by
  obtain ⟨X,Y,_,_,_,_,O,I,ℓ,p,G,L,low,test,node,obs⟩ := h
  refine ⟨P,Family.SpaceN α m,X,Y,_,_,_,_,_,_,_,_,restrictFlow P (Family.flow b κ e μ (s+2)),
    restrictEnergy P (Family.mass b κ e μ (s+2)),(Family.weaken α m).comp P.subtype,
    fun j => restrictFn P (y j),O,I,ℓ.comp P.subtype,p.comp P.subtype,G,L,fp.subspace P,
    tube.restrict hy tan hr,fun v => low v,test,?_,?_⟩
  · intro j hj
    obtain ⟨v,hv,eq,mom⟩ := node j hj
    refine ⟨v,hv,?_,mom⟩
    change ℓ (restrictFn P (y j) : Family.SpaceN α m) = _
    rw [restrictFn_eq (hy j hj),eq]
  · intro j hj w hw
    rw [Submodule.coe_norm,Submodule.coe_sub,avg_in hy hj] at hw
    obtain ⟨d,hd,g,t₀,hg,pg,enc,ht,eq,fg,vel,inMom,outMom,loss⟩ :=
      obs j hj w w.property hw
    refine ⟨d,hd,g,t₀,hg,pg,enc,ht,eq,fg,?_,inMom,outMom,loss⟩
    change ℓ (restrictFn P (Family.flow b κ e μ (s+2) w) : Family.SpaceN α m) = _
    rw [restrictFn_eq (tan j hj w w.property hw)]
    exact vel

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem compatible_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region) (κ e μ t H B c C a A r : ℝ)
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
      ∃ (y : ℕ → Family.SpaceN α m) (P : Submodule ℝ (Family.SpaceN α m)),
        HasBallFP (Family.SpaceN α m) ∧
        TimeRef.Tube (Family.flow b κ e μ (s+2)) (Family.mass b κ e μ (s+2))
          (Family.weaken α m) y N k c C a A r ∧
        (∀ i ≤ N, y i ∈ P) ∧ Tangent P (Family.flow b κ e μ (s+2)) y N r ∧
        CompatibleReadout b s κ e μ t H r f K Z V R N m k y P) :
    Rate U κ e μ t B f := by
  refine tube_limit U κ e μ t H B c C a A r hκ he hp ht hb hB hc hC ha hA hs split fp
    f hf pf ui K kc kv Z V R hz hd hv hr m₀ δ₀ pd ?_
  intro N k hk sk time m hm kt
  obtain ⟨y,P,tfp,tube,hy,tan,obs⟩ := supply N k hk sk time m hm kt
  exact obs.toTube tfp tube hy tan hs.le

#print axioms CompatibleReadout
#print axioms CompatibleReadout.toTube
#print axioms compatible_limit
end EMKG.Full.PositiveStep
