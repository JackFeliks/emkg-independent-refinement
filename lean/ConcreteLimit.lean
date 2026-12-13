import ConcreteReady

/-! An independent space-time rate conditional on the explicit Galerkin
reference and three physical tests. All reference states are in the same
compatible subspace, and the lattice sampler is fixed by the state basis. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α D : Type} [Fintype α] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem concrete_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t H Q B r ρ A : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hs : 0 < r) (hρ : 0 < ρ) (ord : 4 ≤ s)
    (D₀ W : Family.Sets α) (d : Family.Domain D₀ b (s+2) lattice)
    (w : Family.Domain W b (s+1) lattice) (kw : Family.CompactRange W b (s+1))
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
    (m₀ : ℕ) (η₀ δ₀ : ℝ) (pe : 0 < η₀) (pd : 0 < δ₀)
    (supply : ∀ (n N : ℕ) (k : ℝ), spacing n ≤ η₀ → 0 < k → k ≤ δ₀ →
      (N:ℝ)*k ≤ t → ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ (spacing n)^2 → (m:ℝ)⁻¹ ≤ k^2 →
      ∃ y : ℕ → Family.SpaceN α m, Family.Reference D₀ W b s κ e μ H r ρ A y N k ∧
        (∀ i ≤ N, y i ∈ Family.derivativeSpace b m) ∧
        Family.ConcreteTests b s κ e μ t H Q r f K Z V R n N m k y) :
    Rate U κ e μ t B f := by
  obtain ⟨hc,mom⟩ := lattice_spec
  obtain ⟨c,C,a,η,hc₀,hC,ha,hη,tube⟩ :=
    Family.uniform_tube (e:=e) (m:=μ) d w kw hκ ord hc mom H r ρ hs hρ
  refine tube_branch U κ e μ t H Q B c C a A r hκ he hp ht hH hQ hB hc₀ hC ha hA hs
    split fp f hf pf ui K kc kv Z V R hz hd hv hr m₀ η₀ (min δ₀ η) pe (lt_min pd hη) ?_
  intro n N k sh hk sk time m hm space kt
  have pm : 0 < m := (Nat.zero_le m₀).trans_lt hm
  have hn : 0 < (m:ℝ) := by exact_mod_cast pm
  obtain ⟨y,ref,hy,tests⟩ := supply n N k sh hk (sk.trans (min_le_left _ _)) time m hm space kt
  have tan := (Family.derivative_tangent b s κ e μ hκ).tube kw hn hρ.le ref.weak
  exact tests.ready (grid_hasBallFP fp _) (tube hn y N k A hk (sk.trans (min_le_right _ _)) ref)
    hy tan hκ kw ref.weak hs.le hρ.le ((mul_nonneg (Nat.cast_nonneg _) hk.le).trans time)

#print axioms concrete_limit
end EMKG.Full.PositiveStep
