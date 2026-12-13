import NearFlatReference
import ConcreteLimit
import LatticeRate

/-! No time comparison solution, observation estimate, reference test,
coefficient family, or compatibility hypothesis is supplied here. The
profile family on a fixed neighborhood is still an explicit premise. -/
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

theorem near_flat_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region)
    (κ e μ t B : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hB : 0 ≤ B) (ord : 4 ≤ s)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f) (a : Family.NearFlat s t f)
    (K : Set D) (kc : IsCompact K) (kv : Convex ℝ K)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (hz : ∀ p ∈ K ×ˢ slabBox t 1, ContDiffAt ℝ 1 Z p)
    (hd : ∀ p ∈ K ×ˢ slabBox t 1, Domain (Z p))
    (hv : ContDiffOn ℝ 1 V (K ×ˢ slabBox t 1))
    (hr : ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ (K ×ˢ slabBox t 1), ContDiffAt ℝ 3 R z)
    (m₀ : ℕ) (δ r₀ : ℝ) (pd : 0 < δ) (pr : 0 < r₀)
    (profiles : ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → ∀ j < N, ∀ w ∈ Family.derivativeSpace b m,
      ‖w-avg (Family.exactNodes b s m f k j) (Family.exactNodes b s m f k (j+1))‖ ≤ r₀ →
      ∃ d ∈ K, EncodesSlice κ e μ t Z V R d
        (GravityEquation.fields (Family.freeze (Family.poly b (s+2) w)))) :
    Rate U κ e μ t B f := by
  obtain ⟨D₀,W,d,w,kw,r,ρ,H,A,hs,hρ,hH,hA,ref⟩ := a.reference b ord hf pf hκ law
  obtain ⟨J₀,Q,hJ,hQ,bound,nodes,stages⟩ := Family.observation_bounds b κ e μ t s d ord hκ f hf pf
  have pos := zero_le_one.trans hH
  refine concrete_limit b s U κ e μ t (max H J₀) Q B (min r r₀) ρ A hκ he hp ht
    (pos.trans (le_max_left _ _)) hQ hB hA (lt_min hs pr) hρ ord D₀ W d w kw split fp
    f hf pf ui K kc kv Z V R hz hd hv hr m₀ 1 δ zero_lt_one pd ?_
  intro n N k _sh hk sk time m hm _space kt
  have pm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le m₀).trans_lt hm
  let y := Family.exactNodes b s m f k
  have base := ref pm hk time kt
  have tests : Family.TailTests b s κ e μ t J₀ Q (min r r₀) f K Z V R n N m k := by
    refine ⟨fun j hj => nodes n m pm (j*k) ⟨by positivity,?_⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hk.le).trans time
    · intro j hj z hz close
      have hd' : z ∈ D₀ m := by
        simpa only [add_sub_cancel] using base.strong j hj _ (close.trans (min_le_left _ _))
      exact ⟨profiles N k hk sk time m hm kt j hj z hz (close.trans (min_le_right _ _)),
        stages n m pm z hz hd'⟩
  exact ⟨y,base.resize (min_le_left _ _) pos (le_max_left _ _),
    fun _ _ => Family.projected_mem b _ _ f hf pf _,
    tests.concrete (le_max_right _ _) (fun i z _ =>
      (bound m n i z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hf⟩

#print axioms near_flat_limit
#print axioms Rate.lattice
#print axioms Rate.lattice_converges
end EMKG.Full.PositiveStep
