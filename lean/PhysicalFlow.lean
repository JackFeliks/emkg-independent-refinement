import PhysicalMatch
import SignedLimit

/-! Physical specializations of the estimates and flow. All principal identities
are supplied by the Hessian calculation. -/
noncomputable section
namespace EMKG.Full
open Set Filter Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q physical_match)
open scoped Real
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 110000

theorem chart_match (U : Region) (κ : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) :
    ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X :=
  fun X hX => physical_match κ X hκ (hp _ hX) (U.good X hX).2

theorem physical_coupled_interval (U : Region) (κ e μ L : ℝ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hκ : κ ≠ 0) :
    ∃ η c B D : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (u v : ℝ → Phase G) (τ M t : ℝ),
      |h| ≤ η → h ≠ 0 → e ≠ 0 → Commuting T →
      (∀ s ∈ Icc 0 τ, OnShell T h κ e μ u s) →
      (∀ s ∈ Icc 0 τ, Inside T h U (u s)) → (∀ s ∈ Icc 0 τ, Inside T h U (v s)) →
      (∀ s ∈ Icc 0 τ, Consistent T h κ e μ v L M s) → t ∈ Icc 0 τ →
      c * defectSq T h (u t-v t) + c*M ≤
        (B * defectSq T h (u 0-v 0) + c*M) * Real.exp (D/c*t) :=
  coupled_interval U κ e μ L hp ht (chart_match U κ hκ hp)

#print axioms physical_coupled_interval

theorem physical_coupled_flow (U : Region) (κ e μ L τ A P δ V₀ : ℝ)
    (he : e ≠ 0) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hδ : 0 < δ) (hV : 0 < V₀)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hκ : κ ≠ 0) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {G : Type} [Fintype G] [Nonempty G]
      (T : Shifts G) (h : ℝ) (v : ℝ → Phase G) (y : Phase G), 0 < h → h < η →
      Prepared T h U v κ e μ L τ A P δ V₀ y →
      ∃ u : ℝ → Phase G, Solves T h κ e μ U v τ C y u :=
  coupled_flow U κ e μ L τ A P δ V₀ he hτ hA hP hδ hV hp ht (chart_match U κ hκ hp)

#print axioms physical_coupled_flow

theorem physical_torus_limit (U : Region) (κ e μ L τ P δ : ℝ) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hP : 0 ≤ P) (hδ : 0 < δ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hκ : κ ≠ 0)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n))
    (data : ∀ᶠ n in atTop, Buffer (moves n) (spacing n) U (v n) δ τ ∧
      Tested (moves n) (spacing n) κ e μ (v n) L τ
        (fun y => FirstBound (moves n) (spacing n) y P)) :
    GridConclusion U κ e μ τ v :=
  torus_limit U κ e μ L τ P δ he hτ hP hδ hp ht (chart_match U κ hκ hp) v data

#print axioms physical_torus_limit

theorem physical_signed_torus_limit (U : Region) (κ e μ L τ P δ : ℝ) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hP : 0 ≤ P) (hδ : 0 < δ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (hκ : κ ≠ 0)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n))
    (data : ∀ᶠ n in atTop, Buffer (moves n) (spacing n) U (v n) δ τ ∧
      Tested (moves n) (spacing n) κ e μ (v n) L τ
        (fun y => SignedBound (moves n) (spacing n) y P)) :
    GridConclusion U κ e μ τ v :=
  signed_torus_limit U κ e μ L τ P δ he hτ hP hδ hp ht (chart_match U κ hκ hp) v data

#print axioms physical_signed_torus_limit

end EMKG.Full
