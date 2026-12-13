import GalerkinTube
import GalerkinTransfer
import FourierData

/-! The representative reference ball and the readout are explicit
remaining hypotheses. All local energy data now come from the physical
Fourier formulas on two sets, fixed before the discretizations. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

structure Neighborhood (D W : Sets α) (s : ℕ)
    (H r ρ : ℝ) {n : ℕ} (y : ℕ → SpaceN α n) (steps : ℕ) : Prop where
  node : ∀ i ≤ steps, ∀ z, ‖z‖ ≤ 3*r → weaken α n (y i+z) ∈ W n
  strong : ∀ i < steps, ∀ z, ‖z‖ ≤ r → avg (y i) (y (i+1)) + z ∈ D n
  weak : ∀ i < steps, ∀ z, ‖z‖ ≤ r → ∀ v,
    ‖weaken α n (v-(avg (y i) (y (i+1))+z))‖ ≤ ρ → weaken α n v ∈ W n
  smooth : ∀ i < steps, Size (s+3) (mode n)
    (fun l => ‖filtered (s+2) (avg (y i) (y (i+1))) l‖) H

theorem time_solution {D W : Sets α} (d : Domain D b (s+2) C)
    (w : Domain W b (s+1) C) (kW : CompactRange W b (s+1))
    (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 1 ≤ C) (mom : Moment C)
    (H r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (T : ℝ) (ha : 0 ≤ A) :
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
    ∀ {n : ℕ}, 0 < (n:ℝ) → ∀ (y : ℕ → SpaceN α n) (steps : ℕ) (k : ℝ),
      0 < k → k ≤ η → (steps:ℝ)*k ≤ T → HasBallFP (SpaceN α n) →
      Reference D W b s κ e m H r ρ A y steps k →
      ∃ x : ℕ → SpaceN α n, x 0 = y 0 ∧
        (∀ i < steps, x (i+1)-x i = k • flow b κ e m (s+2) (avg (x i) (x (i+1)))) ∧
        (∀ i ≤ steps, ‖x i-y i‖ ≤ R*k^2) ∧ R*k^2 ≤ r := by
  obtain ⟨c,B,P,η,hc₀,hB,hP,hη,g⟩ :=
    uniform_tube (e:=e) (m:=m) d w kW hκ hs hc mom H r ρ hr hρ
  obtain ⟨ε,R,hε,hR,u⟩ := time_nodes c B P A T r hc₀ hB hP ha hr
  refine ⟨min η ε,R,lt_min hη hε,hR,?_⟩
  intro n hn y steps k hk sk len fp ref
  exact u _ _ _ y steps k hk (sk.trans (min_le_right _ _)) len fp
    (g hn y steps k A hk (sk.trans (min_le_left _ _)) ref)

#print axioms time_solution
end Family
end EMKG.Uniform.Torus

namespace EMKG.Full.PositiveStep
open Set Relative TimeRef Repair.JetVariation
open EMKG.Uniform.Torus
open CoupledSymbol (State)
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

variable {α D : Type} [Fintype α]


variable [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem physical_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region) (κ e μ t H B r ρ : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hb : 1 ≤ H) (hB : 0 ≤ B)
    (hs : 0 < r) (hρ : 0 < ρ) (ord : 4 ≤ s)
    (D₀ W : Family.Sets α) (d : Family.Domain D₀ b (s+2) lattice)
    (w : Family.Domain W b (s+1) lattice) (kw : Family.CompactRange W b (s+1))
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
      ∀ m : ℕ, m₀ < m → (m:ℝ)⁻¹ ≤ k^2 →
      ∃ y : ℕ → Family.SpaceN α m, HasBallFP (Family.SpaceN α m) ∧
        Family.Neighborhood D₀ W s H r ρ y N ∧
        ExactSlices (s+2) κ e μ t f (Family.flow b κ e μ (s+2)) y N m k H ∧
        Readout b s κ e μ t H r f K Z V R N m k y) :
    Rate U κ e μ t B f := by
  obtain ⟨hc,mom⟩ := lattice_spec
  obtain ⟨c,C,a,η,hc₀,hC,ha,hη,tube⟩ :=
    Family.uniform_tube (e:=e) (m:=μ) d w kw hκ ord hc mom H r ρ hs hρ
  obtain ⟨_,_,_,tc,pa⟩ := budgets s hb (le_refl (0:ℝ))
  refine galerkin_limit b s U κ e μ t H B c C a (defectCost s H) r
    hκ he hp ht hb hB hc₀ hC ha pa hs split fp f hf pf ui K kc kv Z V R hz hd hv hr
    m₀ (min δ₀ η) (lt_min pd hη) ?_
  intro N k hk sk time m hm kt
  have pm := (Nat.zero_le m₀).trans_lt hm
  obtain ⟨y,tfp,near,path,obs⟩ := supply N k hk (sk.trans (min_le_left _ _)) time m hm kt
  have ex := exact_slices (show 4 ≤ s+2 by omega) mom (zero_le_one.trans hc) (zero_le_one.trans hb) path
  have ok := projected_consistency law hk time pm kt (projected_of_filter ex)
  exact ⟨y,tfp,tube (by exact_mod_cast pm) y N k _ hk (sk.trans (min_le_right _ _))
    ⟨near.node,near.strong,near.weak,near.smooth,consistency_bound hk tc ok⟩,obs⟩

#print axioms physical_limit
end EMKG.Full.PositiveStep
