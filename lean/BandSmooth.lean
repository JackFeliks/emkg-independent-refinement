import BandState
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
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

theorem poly_smooth (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) :
    ContDiff ℝ ∞ (poly b s z) := by
  simp_rw [show poly b s z = _ from funext (poly_sum b s z)]
  have g (d : Freq) : ContDiff ℝ ∞ (fun x : Spatial => phase x d) := by
    unfold phase PositiveStep.argument
    have ofReal : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  have re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  apply ContDiff.sum
  intro i _
  exact (re.comp (ContDiff.sum fun k _ => (g (mode n k)).mul contDiff_const)).smul contDiff_const

theorem poly_periodic (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n)
    (x y : Spatial) (h : wrap x = wrap y) : poly b s z x = poly b s z y := by
  have he (d : Freq) : phase x d = phase y d := by rw [← character,← character,h]
  simp only [poly_sum,he]

#print axioms poly_smooth
#print axioms poly_periodic
end Family
end EMKG.Uniform.Torus
