import PhysicalLimit
import SubspaceTransfer
import SubspaceFP

/-! The compatible branch uses the chart supplied by the existing weak
reference neighborhood. The independent lattice transfer needs just the
lattice ball fixed-point hypothesis for both implicit constructions. -/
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

def ChartTangent (b : Module.Basis α ℝ State) (s : ℕ) (κ e m : ℝ)
    (P : ∀ n : ℕ, Submodule ℝ (SpaceN α n)) :=
  ∀ n : ℕ, 0 < (n:ℝ) → ∀ z ∈ P n,
    (∀ x, (q (trial b (s+2) z x).1.1).PosDef) →
    (∀ x, 0 < N (trial b (s+2) z x).1.1) → flow b κ e m (s+2) z ∈ P n

theorem CompactRange.trial_mem {W : Sets α} (kw : CompactRange W b s)
    {z : SpaceN α n} (hz : weaken α n z ∈ W n) (x : Spatial) :
    trial b (s+1) z x ∈ kw.K := by
  rw [← trial_weaken]
  exact kw.member (ix _ hz) x

theorem ChartTangent.tube {W : Sets α} {P : ∀ n : ℕ, Submodule ℝ (SpaceN α n)}
    (tan : ChartTangent b s κ e m P) (kw : CompactRange W b (s+1))
    (hn : 0 < (n:ℝ)) {r ρ : ℝ} (hρ : 0 ≤ ρ) {y : ℕ → SpaceN α n} {steps : ℕ}
    (weak : ∀ i < steps, ∀ z, ‖z‖ ≤ r → ∀ v,
      ‖weaken α n (v-(avg (y i) (y (i+1))+z))‖ ≤ ρ → weaken α n v ∈ W n) :
    Tangent (P n) (flow b κ e m (s+2)) y steps r := by
  intro i hi z hz h
  have hw := weak i hi _ h z (by
    rw [add_sub_cancel,sub_self,map_zero,norm_zero]
    exact hρ)
  exact tan n hn z hz (fun x => kw.pos _ (kw.trial_mem hw x))
    (fun x => kw.lapse _ (kw.trial_mem hw x))

theorem invariant_solution {D W : Sets α} (d : Domain D b (s+2) C)
    (w : Domain W b (s+1) C) (kW : CompactRange W b (s+1))
    (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 1 ≤ C) (mom : Moment C)
    (H r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (T : ℝ) (ha : 0 ≤ A)
    (P : ∀ n, Submodule ℝ (SpaceN α n)) (tan : ChartTangent b s κ e m P) :
    ∃ η R : ℝ, 0 < η ∧ 0 ≤ R ∧
    ∀ {n : ℕ}, 0 < (n:ℝ) → ∀ (y : ℕ → SpaceN α n) (steps : ℕ) (k : ℝ),
      0 < k → k ≤ η → (steps:ℝ)*k ≤ T → HasBallFP (SpaceN α n) →
      Reference D W b s κ e m H r ρ A y steps k → (∀ i ≤ steps, y i ∈ P n) →
      ∃ x : ℕ → SpaceN α n, x 0 = y 0 ∧
        (∀ i < steps, x (i+1)-x i = k • flow b κ e m (s+2) (avg (x i) (x (i+1)))) ∧
        (∀ i ≤ steps, ‖x i-y i‖ ≤ R*k^2) ∧ R*k^2 ≤ r ∧
        (∀ i ≤ steps, x i ∈ P n) ∧
        ∀ i < steps, avg (x i) (x (i+1)) ∈ P n ∧
          flow b κ e m (s+2) (avg (x i) (x (i+1))) ∈ P n ∧
          ‖avg (x i) (x (i+1)) - avg (y i) (y (i+1))‖ ≤ R*k^2 := by
  obtain ⟨c,B,Q,η,hc₀,hB,hP,hη,g⟩ :=
    uniform_tube (e:=e) (m:=m) d w kW hκ hs hc mom H r ρ hr hρ
  obtain ⟨ε,R,hε,hR,u⟩ := subspace_nodes c B Q A T r hc₀ hB hP ha hr
  refine ⟨min η ε,R,lt_min hη hε,hR,?_⟩
  intro n hn y steps k hk sk len fp ref hy
  exact u _ _ _ y steps k (P n) hk (sk.trans (min_le_right _ _)) len (fp.subspace _)
    (g hn y steps k A hk (sk.trans (min_le_left _ _)) ref) hy (tan.tube kW hn hρ.le ref.weak)

#print axioms CompactRange.trial_mem
#print axioms ChartTangent.tube
#print axioms invariant_solution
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
theorem invariant_limit (b : Module.Basis α ℝ State) (s : ℕ) (U : Region) (κ e μ t H B r ρ : ℝ)
    (hκ : κ ≠ 0) (he : e ≠ 0) (hp : ∀ X ∈ U.chart, (Physical.q X).PosDef)
    (ht : ∀ X ∈ U.chart, Timelike X)
    (hb : 1 ≤ H) (hB : 0 ≤ B)
    (hs : 0 < r) (hρ : 0 < ρ) (ord : 4 ≤ s)
    (D₀ W : Family.Sets α) (d : Family.Domain D₀ b (s+2) lattice)
    (w : Family.Domain W b (s+1) lattice) (kw : Family.CompactRange W b (s+1))
    (P : ∀ n, Submodule ℝ (Family.SpaceN α n)) (tan : Family.ChartTangent b s κ e μ P)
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
      ∃ y : ℕ → Family.SpaceN α m,
        Family.Neighborhood D₀ W s H r ρ y N ∧
        ExactSlices (s+2) κ e μ t f (Family.flow b κ e μ (s+2)) y N m k H ∧
        (∀ i ≤ N, y i ∈ P m) ∧ CompatibleReadout b s κ e μ t H r f K Z V R N m k y (P m)) :
    Rate U κ e μ t B f := by
  obtain ⟨hc,mom⟩ := lattice_spec
  obtain ⟨c,C,a,η,hc₀,hC,ha,hη,tube⟩ :=
    Family.uniform_tube (e:=e) (m:=μ) d w kw hκ ord hc mom H r ρ hs hρ
  obtain ⟨_,_,_,tc,pa⟩ := budgets s hb (le_refl (0:ℝ))
  refine compatible_limit b s U κ e μ t H B c C a (defectCost s H) r
    hκ he hp ht hb hB hc₀ hC ha pa hs split fp f hf pf ui K kc kv Z V R hz hd hv hr
    m₀ (min δ₀ η) (lt_min pd hη) ?_
  intro N k hk sk time m hm kt
  have pm := (Nat.zero_le m₀).trans_lt hm
  obtain ⟨y,near,path,hy,obs⟩ := supply N k hk (sk.trans (min_le_left _ _)) time m hm kt
  have ex := exact_slices (show 4 ≤ s+2 by omega) mom (zero_le_one.trans hc) (zero_le_one.trans hb) path
  have ok := projected_consistency law hk time pm kt (projected_of_filter ex)
  have hn : 0 < (m:ℝ) := by exact_mod_cast pm
  exact ⟨y,P m,grid_hasBallFP fp _,tube hn y N k _ hk (sk.trans (min_le_right _ _))
    ⟨near.node,near.strong,near.weak,near.smooth,consistency_bound hk tc ok⟩,
    hy,tan.tube kw hn hρ.le near.weak,obs⟩

#print axioms invariant_limit
end EMKG.Full.PositiveStep
