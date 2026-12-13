import AmbientConvolution
import Synthesis

/-! Isometric synthesis on a normalized three-torus. Coordinates in
Spatial have physical period 2π, while UnitAddTorus uses period 1. -/

noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory UnitAddTorus EMKG.Full
open scoped ENNReal Real
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

abbrev Point := UnitAddTorus (Fin 3)
abbrev μ : Measure Point := Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
instance prob : IsProbabilityMeasure μ := by unfold μ; infer_instance
abbrev Space := Lp ℂ 2 μ

def synthesis : Ambient ℂ ≃ₗᵢ[ℂ] Space :=
  (mFourierBasis (d:=Fin 3)).repr.symm

theorem coefficient (u : Ambient ℂ) (n : Freq) :
    mFourierCoeff (synthesis u) n = u n := by
  exact (mFourierBasis_repr (synthesis u) n).symm.trans
    (congrArg (fun v : Ambient ℂ => v n) (synthesis.symm_apply_apply u))

theorem synthesis_series (u : Ambient ℂ) :
    HasSum (fun n => u n • mFourierLp 2 n) (synthesis u) := by
  exact (hasSum_mFourier_series_L2 (synthesis u)).congr_fun fun n =>
    congrArg (fun z : ℂ => z • mFourierLp 2 n) (coefficient u n).symm

theorem parseval (u : Ambient ℂ) :
    HasSum (fun n => ‖u n‖^2) (∫ x, ‖synthesis u x‖^2 ∂μ) := by
  exact (hasSum_sq_mFourierCoeff (synthesis u)).congr_fun fun n =>
    congrArg (fun z : ℂ => ‖z‖^2) (coefficient u n).symm

theorem physical_norm (u : Ambient ℂ) : (∫ x, ‖synthesis u x‖^2 ∂μ) = ‖u‖^2 :=
  (parseval u).unique (iso u)

def wrap (x : Spatial) : Point := fun j => ((x j / (2*π) : ℝ) : UnitAddCircle)

theorem character (n : Freq) (x : Spatial) : mFourier n (wrap x) = Series.phase x n := by
  simp only [mFourier, ContinuousMap.coe_mk, wrap, fourier_coe_apply, Complex.ofReal_one,
    div_one,Series.phase,PositiveStep.argument,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  rw [← Complex.exp_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

def kernel (a : Freq → ℂ) : C(Point, ℂ) := ∑' n, a n • mFourier n
variable {a : Freq → ℂ}

theorem kernel_series (h : Summable (fun n => ‖a n‖)) :
    HasSum (fun n => a n • mFourier n) (kernel a) := by
  apply Summable.hasSum
  exact Summable.of_norm (by simpa only [norm_smul,mFourier_norm,mul_one] using h)

theorem kernel_apply (h : Summable (fun n => ‖a n‖)) (x : Point) :
    HasSum (fun n => a n * mFourier n x) (kernel a x) := by
  simpa only [map_smul,smul_eq_mul] using! (ContinuousMap.evalCLM ℂ x).hasSum (kernel_series h)

theorem kernel_physical (h : Summable (fun n => ‖a n‖)) (x : Spatial) :
    kernel a (wrap x) = Series.synth a x := by
  rw [← (kernel_apply h (wrap x)).tsum_eq]
  exact tsum_congr fun n => by rw [character,mul_comm]; rfl

#print axioms synthesis_series
#print axioms coefficient
#print axioms physical_norm
#print axioms character
#print axioms kernel_physical

end EMKG.Uniform.Torus
