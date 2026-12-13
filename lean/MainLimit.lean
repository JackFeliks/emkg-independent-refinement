import Filtered

/-! The grid index can tend to infinity and the time step to zero
independently. The hypotheses on the auxiliary spatial family quantify
over the time step and cutoff only. -/
noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation Filter
open scoped Topology
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

def Rate (U : Region) (κ e μ t B : ℝ) (f : Fields) : Prop :=
  ∃ η δ b : ℝ, 0 < η ∧ 0 < δ ∧ 0 ≤ b ∧
  ∀ (n N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)), spacing n ≤ η → 0 < k → k ≤ δ →
    (N:ℝ)*k ≤ t → observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
    Approximation U κ e μ f n N k (b*((spacing n)^2+k^2)) x₀

theorem Rate.converges {U : Region} {κ e μ t B : ℝ} {f : Fields}
    (rate : Rate U κ e μ t B f) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ n ≥ n₀, ∀ (N : ℕ) (k : ℝ) (x₀ : Phase (Grid n)),
      0 < k → k ≤ d → (N:ℝ)*k ≤ t →
      observedRms (moves n) (spacing n) (x₀ - samplePhase f n 0) ≤ B*(spacing n)^2 →
      Approximation U κ e μ f n N k ε x₀ := by
  obtain ⟨η,δ,b,hη,hδ,hb,build⟩ := rate
  obtain ⟨a,ha,small⟩ := close_window (B:=b) hb (show 0 < ε/2 by positivity)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (spacing_limit.eventually
    (ge_mem_nhds (lt_min hη ha)))
  refine ⟨n₀,min δ a,lt_min hδ ha,?_⟩
  intro n hn N k x₀ hk sk time init
  have sh : spacing n ≤ min η a := h₀ n hn
  obtain ⟨x,start,steps,inside,nd,cl⟩ := build n N k x₀
    (sh.trans (min_le_left _ _)) hk (sk.trans (min_le_left _ _)) time init
  have err : b*((spacing n)^2+k^2) ≤ ε := by
    have hh : 0 < spacing n := Repair.ProductWords.step_pos (n+1)
    rw [mul_add]
    exact (add_le_add (small _ hh (sh.trans (min_le_right _ _)))
      (small _ hk (sk.trans (min_le_right _ _)))).trans_eq (add_halves ε)
  exact ⟨x,start,steps,inside,fun i hi => ⟨(nd i hi).1.trans err,(nd i hi).2⟩,
    fun i hi θ hθ => (cl i hi θ hθ).trans err⟩

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem filtered_limit (U : Region) (κ e μ t b B c C a A r : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hb : 1 ≤ b) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 ≤ a) (hA : 0 ≤ A) (hs : 0 < r)
    (split : ∀ L : ℝ, 0 ≤ L → SplitLaw U κ e μ L)
    (fp : ∀ n, BallFP (moves n) (spacing n))
    (f : Fields) (hf : RegularFields f) (pf : PeriodicFields f) (ui : InChart U f t)
    (law : ContinuumLaw κ e μ t f)
    (K : Set D) (kc : IsCompact K) (kv : Convex ℝ K)
    (Z : D × ProfilePoint → Jet) (V : D × ProfilePoint → CanonicalPoint)
    (R : ℝ × (D × ProfilePoint) → CanonicalPoint)
    (hz : ∀ p ∈ K ×ˢ slabBox t 1, ContDiffAt ℝ 1 Z p)
    (hd : ∀ p ∈ K ×ˢ slabBox t 1, Domain (Z p))
    (hv : ContDiffOn ℝ 1 V (K ×ˢ slabBox t 1))
    (hr : ∀ z ∈ Icc (-1:ℝ) 1 ×ˢ (K ×ˢ slabBox t 1), ContDiffAt ℝ 3 R z)
    (m₀ : ℕ) (δ₀ : ℝ) (pd : 0 < δ₀)
    (supply : ∀ (N : ℕ) (k : ℝ), 0 < k → k ≤ δ₀ → (N:ℝ)*k ≤ t →
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 → FilterData κ e μ t b c C a A r f K Z V R N m k) :
    Rate U κ e μ t B f := by
  have pb : 0 ≤ b := zero_le_one.trans hb
  refine torus_branch U κ e μ t (b*b) (b*(b+b*b)) B c C a A r
    hκ he hp ht (by positivity) (by positivity) hB hc hC ha hA hs split fp
    f hf pf ui law K kc kv Z V R hz hd hv hr m₀ 1 δ₀ zero_lt_one pd ?_
  intro n N k sh hk sk time m hm _ kt
  have pm : 0 < m := (Nat.zero_le m₀).trans_lt hm
  exact ready_of_filter hf sh (by exact_mod_cast pm) hb (supply N k hk sk time m hm kt)

#print axioms Rate.converges
#print axioms filtered_limit
end EMKG.Full.PositiveStep
