import CoupledInterval
import ExtendedField
import Invariants
import Slab

/-! Conditional finite-time convergence with existence, uniqueness, energy and
sitewise Gauss conservation. The comparison hypotheses mention no numerical path. -/
noncomputable section
namespace EMKG.Full
open Set Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q)
open scoped Real
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 110000

variable {G : Type} [Fintype G] (T : Shifts G) (h κ e μ : ℝ)
  (U : Region) (v : ℝ → Phase G)

structure Solves (τ C : ℝ) (y : Phase G) (u : ℝ → Phase G) : Prop where
  initial : u 0 = y
  canonical : ∀ s ∈ Icc 0 τ, OnShell T h κ e μ u s
  unique : ∀ w : ℝ → Phase G, w 0 = y → (∀ s ∈ Icc 0 τ, OnShell T h κ e μ w s) →
    EqOn w u (Icc 0 τ)
  admissible : ∀ t ∈ Icc 0 τ, Inside T h U (u t)
  conserved : Invariants T h κ e μ u τ
  accuracy : ∀ t ∈ Icc 0 τ, √(defectSq T h (u t-v t)/Fintype.card G) ≤ C*h^2

/-- All grid-dependent constants used by the auxiliary ODE disappear before
the stability estimate. The full Hamiltonian, with its original canonical
pairing, governs the unique trajectory on the entire requested interval. -/
theorem coupled_flow (U : Region) (κ e μ L τ A P δ V₀ : ℝ)
    (he : e ≠ 0) (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hP : 0 ≤ P) (hδ : 0 < δ) (hV : 0 < V₀)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ {G : Type} [Fintype G] [Nonempty G]
      (T : Shifts G) (h : ℝ) (v : ℝ → Phase G) (y : Phase G), 0 < h → h < η →
      Prepared T h U v κ e μ L τ A P δ V₀ y →
      ∃ u : ℝ → Phase G, Solves T h κ e μ U v τ C y u := by
  obtain ⟨η,C,hη,hC,boot⟩ := coupled_bootstrap U κ e μ L τ A P δ V₀ he hA hP hδ hV hp ht symbols
  refine ⟨η,C,hη,hC,?_⟩
  intro G _ _ T h v y hh small data
  obtain ⟨F,K,B,hl,hb,agree⟩ := extended_field T h κ e μ U hh.ne' he
  obtain ⟨u,h0,ode⟩ := bounded_slab F K B hl hb y τ hτ
  have hc : ContinuousOn u (Icc 0 τ) :=
    fun s hs => (ode s hs).continuousAt.continuousWithinAt
  have cond (s : ℝ) (hs : s ∈ Icc 0 τ) (hi : Inside T h U (u s)) : OnShell T h κ e μ u s :=
    ⟨F (u s),ode s hs,(agree _ hi _).mpr rfl⟩
  have bound := boot T h v u hh small (h0.symm ▸ data) hc cond
  have inside (s : ℝ) (hs : s ∈ Icc 0 τ) := (bound s hs).1
  have law (s : ℝ) (hs : s ∈ Icc 0 τ) := cond s hs (inside s hs)
  refine ⟨u,h0,law,?_,inside,invariants T h κ e μ U u τ hh.ne' he data.commute law inside,
    fun t ht => (bound t ht).2⟩
  intro w hw hflow
  have wc : ContinuousOn w (Icc 0 τ) := by
    intro s hs
    obtain ⟨_,hd,_⟩ := hflow s hs
    exact hd.continuousAt.continuousWithinAt
  have wb := boot T h v w hh small (hw.symm ▸ data) wc (fun s hs _ => hflow s hs)
  refine slab_unique F K hl w u τ ?_ ode (hw.trans h0.symm)
  intro s hs
  obtain ⟨a,hd,ca⟩ := hflow s hs
  rwa [← (agree _ (wb s hs).1 a).mp ca]

#print axioms coupled_flow
end EMKG.Full
