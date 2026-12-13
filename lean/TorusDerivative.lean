import TorusBand

/-! The finite derivative in the coefficient scheme has no hidden
period factor after normalization to physical period 2π. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

open TimeRef PositiveStep

def line (x : Spatial) (a : Fin 3) (t : ℝ) : Spatial := fun j => x j + if j = a then t else 0

theorem argument_line (n : Freq) (x : Spatial) (a : Fin 3) (t : ℝ) :
    argument n (line x a t) = argument n x + (n a : ℝ) * t := by
  simp [argument,line,mul_add,Finset.sum_add_distrib,mul_ite]

theorem phase_derivative (n : Freq) (x : Spatial) (a : Fin 3) :
    HasDerivAt (fun t => Series.phase (line x a t) n)
      (Series.phase x n * (((n a:ℝ):ℂ)*Complex.I)) 0 := by
  have der : HasDerivAt (fun t : ℝ => argument n (line x a t)) (n a : ℝ) 0 := by
    simp_rw [argument_line]
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul (n a:ℝ)).const_add (argument n x)
  have he := (der.ofReal_comp.mul_const Complex.I).cexp
  have zero : line x a 0 = x := by ext; simp [line]
  rw [zero] at he
  exact he

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem band_derivative (ξ : ι → Freq) (R : Fibre α →L[ℝ] Fibre α)
    (hR : ∀ z i, R z i = Complex.I*z i) (a : Fin 3) (z : Modes ι (Fibre α))
    (i : α) (x : Spatial) :
    HasDerivAt (fun t => polynomial ξ z i (wrap (line x a t)))
      (polynomial ξ (D ξ R a z) i (wrap x)) 0 := by
  simp_rw [polynomial_physical]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := (phase_derivative (ξ j) x a).mul_const (z j i)
  rw [diag,PiLp.smul_apply,hR,Complex.real_smul]
  convert! h using 1
  all_goals first | rfl | ring

#print axioms argument_line
#print axioms phase_derivative
#print axioms band_derivative

end EMKG.Uniform.Torus
