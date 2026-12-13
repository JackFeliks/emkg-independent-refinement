import RegScatterVector
import RegGrad

/-! A mixed difference estimate in the full Hamiltonian observation norm.
Only z needs a first difference in mean square. No mesh factor is lost. -/
noncomputable section
namespace EMKG.Full.Selector
open Relative Length
open Repair.ProductWords (axis)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

theorem velocity_rectangle (U : Region) (κ e μ C : ℝ) (he : e ≠ 0) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (h : ℝ) (p q z a b c d : Phase (Grid n)),
      0 < h → Inside (moves n) h U (p+z) → Inside (moves n) h U (q+z) →
      Inside (moves n) h U p → Inside (moves n) h U q →
      (∀ j, ‖J (moves n) h j (p-q)‖ ≤ C*h) →
      (∀ i j, ‖J (moves n) h (moves n i j) q - J (moves n) h j q‖ ≤ C*h) →
      (∀ i j, ‖J (moves n) h (moves n i j) (p-q) - J (moves n) h j (p-q)‖ ≤ C*h^2) →
      Canonical (H (moves n) h κ e μ) omega (p+z) a →
      Canonical (H (moves n) h κ e μ) omega (q+z) b →
      Canonical (H (moves n) h κ e μ) omega p c →
      Canonical (H (moves n) h κ e μ) omega q d →
      defectSq (moves n) h (a-b-c+d) ≤ K * (h^2 * defectSq (moves n) h z +
        ∑ j : Axis, defectSq (moves n) h (translate (axis (n+1) j) z - z)) := by
  obtain ⟨L,hL,rect⟩ := gradient_rectangle U κ e μ C hC
  refine ⟨(180*L)^2 * 7^3,by positivity,?_⟩
  intro n h p q z a b c d hh hpz hqz hp hq dp eq mix ha hb hc hd
  have mass := Stencil.canonical4 hh he hpz hqz hp hq ha hb hc hd
  have est := rect (moves n) h p q z hh.le hpz hqz hp hq dp eq mix
  rw [← Stencil.budget_sum]
  exact Stencil.oriented_mass hh hL _
    (fun σ => ⟨(est σ).1,(est σ).2⟩) mass

#print axioms velocity_rectangle
end EMKG.Full.Selector
