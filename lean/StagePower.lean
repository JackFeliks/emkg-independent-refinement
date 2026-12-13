import CoupledInterval
import PhysicalMatch
import Mathlib

/-! A positive state comparison and its derivative at a single midpoint.
Only the values and the velocities of the two straight lines at zero
are used. No dynamics or tube condition at nonzero line times is assumed. -/

noncomputable section
namespace EMKG.Full.PositiveStep
open Set Relative Repair.JetVariation
open Repair.Midpoint.Gauge (Shifts)
open Physical (coeff wave q physical_match)

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 110000

variable {G : Type}

def line (x a : Phase G) (s : ℝ) : Phase G := x + s • a

def val [Fintype G] (T : Shifts G) (h κ e μ K W : ℝ) (x u : Phase G) : ℝ :=
  coupled T h κ e μ (fun _ => x) (fun _ => u) K W 0

/-- The constants are selected before the grid. The first estimate applies
to either endpoint, the second to any single canonical stage. The reference
velocity d may differ from its canonical value b by an observed residual. -/
theorem stage_power (U : Region) (κ e μ L : ℝ) (hκ : κ ≠ 0)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X) :
    ∃ η c B K W D : ℝ, 0 < η ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 ≤ W ∧ 0 ≤ D ∧
      (∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (x u : Phase G),
        |h| ≤ η → Inside T h U x → Inside T h U u →
        c * defectSq T h (x-u) ≤ val T h κ e μ K W x u ∧
        val T h κ e μ K W x u ≤ B * defectSq T h (x-u)) ∧
      ∀ {G : Type} [Fintype G] (T : Shifts G) (h : ℝ) (x u a b d : Phase G) (M : ℝ),
        h ≠ 0 → e ≠ 0 → Commuting T → Inside T h U x → Inside T h U u →
        Canonical (H T h κ e μ) omega x a → Canonical (H T h κ e μ) omega u b →
        ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => u) 0) L →
        (∀ i, ‖J T h i d‖ ≤ L) → defectSq T h (d-b) ≤ M →
        ∃ p : ℝ, HasDerivAt (fun s => val T h κ e μ K W (line x a s) (line u d s)) p 0 ∧
          p ≤ D * (defectSq T h (x-u) + M) := by
  have symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X :=
    fun X hX => physical_match κ X hκ (hp _ hX) (U.good X hX).2
  obtain ⟨η,c,B,K,W,hη,hc,hB,hK,hW,eqv⟩ :=
    coupled_equivalence U κ e μ hp symbols (lower_timelike U e μ hp ht)
  obtain ⟨D,hD,rate⟩ := coupled_differential U κ e μ L K W hK hW hp symbols
  refine ⟨η,c,B,K,W,D,hη,hc,hB,hK,hW,hD,?_,?_⟩
  · intro G _ T h x u small hx hu
    exact eqv T h (fun _ => x) (fun _ => u) 0 small hx hu
  intro G _ T h x u a b d M hh he comm hx hu ha hb ref speed defect
  have line0 (y v : Phase G) : line y v 0 = y := by simp only [line, zero_smul, add_zero]
  have tangent (y v : Phase G) : HasDerivAt (line y v) v 0 := by
    have hline :=
      (hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
    rw [one_smul, zero_add] at hline
    exact hline
  have ix : Inside T h U (line x a 0) := by rw [line0]; exact hx
  have iu : Inside T h U (line u d 0) := by rw [line0]; exact hu
  have hr : ReferenceBounds T (2*h)⁻¹ (readout T h κ (line u d) 0) L := by
    change ReferenceBounds T (2*h)⁻¹ (readout T h κ (fun _ => line u d 0) 0) L
    rw [line0]
    exact ref
  have shell : OnShell T h κ e μ (line x a) 0 :=
    ⟨a, tangent x a, by rw [line0]; exact ha⟩
  have cons : Consistent T h κ e μ (line u d) L M 0 :=
    ⟨hr, d, b, tangent u d, by rw [line0]; exact hb, speed, defect⟩
  obtain ⟨g,r,data⟩ := reference_data T h κ U (line u d) L 0
    (by intro s hs; rw [le_antisymm hs.2 hs.1]; exact (tangent u d).differentiableAt)
    (by intro s hs; rw [le_antisymm hs.2 hs.1]; exact iu)
    (by intro s hs; rw [le_antisymm hs.2 hs.1]; exact hr)
  obtain ⟨waveLaw,configLaw⟩ := data 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨hd,hpwr⟩ := rate T h (line x a) (line u d) g r M 0 hh he comm
    ⟨shell,ix,iu,waveLaw,configLaw⟩ cons
  rw [line0, line0] at hpwr
  exact ⟨_, hd.hasDerivAt, hpwr⟩

#print axioms stage_power

end EMKG.Full.PositiveStep

