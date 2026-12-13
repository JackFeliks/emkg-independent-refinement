import SignedConsistency
import Pointwise

/-! A sufficient signed-step test for the reference residual. Its witness
must be supplied and justified for a concretely transferred continuum path. -/
noncomputable section
namespace EMKG.Full
open Set Filter Repair.JetVariation
open Physical (coeff wave q)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 110000

theorem signed_torus_limit (U : Region) (κ e μ L τ P δ : ℝ) (he : e ≠ 0) (hτ : 0 ≤ τ)
    (hP : 0 ≤ P) (hδ : 0 < δ)
    (hp : ∀ X ∈ U.chart, (q X).PosDef) (ht : ∀ X ∈ U.chart, Timelike X)
    (symbols : ∀ X ∈ U.chart, Match (coeff κ) (wave κ) X)
    (v : ∀ n : ℕ, ℝ → Phase (Grid n))
    (data : ∀ᶠ n in atTop, Buffer (moves n) (spacing n) U (v n) δ τ ∧
      Tested (moves n) (spacing n) κ e μ (v n) L τ
        (fun y => SignedBound (moves n) (spacing n) y P)) :
    GridConclusion U κ e μ τ v := by
  apply torus_limit U κ e μ L τ P δ he hτ hP hδ hp ht symbols
  filter_upwards [data] with n hn
  refine ⟨hn.1, ?_⟩
  intro t h
  obtain ⟨r,d,b,hd,hb,hl,hs⟩ := hn.2 t h
  exact ⟨r,d,b,hd,hb,hl,signed_first_bound _ _ _ P (Repair.ProductWords.step_pos (n+1)).le hs⟩

#print axioms signed_torus_limit
end EMKG.Full
