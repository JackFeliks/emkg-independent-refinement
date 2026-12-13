import BandSmooth
import DerivativeFilter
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

def projectReal (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (u : Spatial → State) : SpaceN α n :=
  WithLp.toLp 2 fun k => WithLp.toLp 2 fun i =>
    (p (mode n k) : ℂ) * sourceCoeff (fun x => b.coord i (u x)) (mode n k)

def four (a : Freq → ℝ) (z : SpaceN α n) (i : α) (x : Spatial) : ℂ :=
  ∑ k, phase x (mode n k) * ((a (mode n k) : ℂ) * z k i)

def reconstruct (b : Module.Basis α ℝ State) (a : Freq → ℝ)
    (z : SpaceN α n) (x : Spatial) : State :=
  ∑ i, (four a z i x).re • b i

def inputWeight (s n : ℕ) (d : Freq) := (wt s d)⁻¹ * taper n d

theorem input_even (s n : ℕ) (d : Freq) : inputWeight s n (-d) = inputWeight s n d := by
  simp only [inputWeight,wt,taper,norm_neg]

theorem four_input (s : ℕ) (z : SpaceN α n) (i : α) (x : Spatial) :
    four (inputWeight s n) z i x = ∑ k, phase x (mode n k) * filtered s z k i := by
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * ((wt s (mode n k))⁻¹ • (taper n (mode n k) • z k i))
  simp only [inputWeight,Complex.ofReal_mul,Complex.real_smul,mul_assoc]

theorem reconstruct_input (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) :
    reconstruct b (inputWeight s n) z = poly b s z := by
  funext x
  simp only [reconstruct,four_input,poly_sum]

theorem four_project (b : Module.Basis α ℝ State) (n : ℕ) (a p : Freq → ℝ)
    (u : Spatial → State) (i : α) (x : Spatial) :
    four a (projectReal b n p u) i x =
      ∑ k, phase x (mode n k) * (((a (mode n k) * p (mode n k) : ℝ) : ℂ) *
        sourceCoeff (fun z => b.coord i (u z)) (mode n k)) := by
  simp only [four,projectReal,PiLp.toLp_apply,Complex.ofReal_mul,mul_assoc]

theorem four_add (a : Freq → ℝ) (z v : SpaceN α n) (i : α) (x : Spatial) :
    four a (z+v) i x = four a z i x + four a v i x := by
  simp only [four,PiLp.add_apply,mul_add,Finset.sum_add_distrib]

theorem four_smul (a : Freq → ℝ) (z : SpaceN α n) (r : ℝ) (i : α) (x : Spatial) :
    four a (r • z) i x = r • four a z i x := by
  unfold four
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [PiLp.smul_apply, Complex.real_smul]
  ring

theorem reconstruct_add (b : Module.Basis α ℝ State) (a : Freq → ℝ) (z v : SpaceN α n) :
    reconstruct b a (z+v) = reconstruct b a z + reconstruct b a v := by
  funext x
  simp only [reconstruct,four_add,Complex.add_re,add_smul,Finset.sum_add_distrib,Pi.add_apply]

theorem reconstruct_smul (b : Module.Basis α ℝ State) (a : Freq → ℝ) (z : SpaceN α n) (r : ℝ) :
    reconstruct b a (r • z) = r • reconstruct b a z := by
  funext x
  simp only [reconstruct,four_smul,Complex.smul_re,Pi.smul_apply,Finset.smul_sum,smul_smul,
    smul_eq_mul]

theorem reconstruct_smooth (b : Module.Basis α ℝ State) (a : Freq → ℝ) (z : SpaceN α n) :
    ContDiff ℝ ∞ (reconstruct b a z) := by
  have g (d : Freq) : ContDiff ℝ ∞ (fun x : Spatial => phase x d) := by
    unfold phase PositiveStep.argument
    have ofReal : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  unfold reconstruct four
  apply ContDiff.sum
  intro i _
  exact (Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ =>
    (g (mode n k)).mul contDiff_const)).smul contDiff_const

#print axioms reconstruct_input
#print axioms four_project
#print axioms reconstruct_smooth
end Family
end EMKG.Uniform.Torus
