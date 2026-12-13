import QuantumGauss

/-! Smeared finite-dimensional constraints on the exact Gauss surface.
Only the derivative of the variable gauge parameter drops out there.
The gauge generator itself is retained until its bracket vanishes. -/
noncomputable section
namespace EMKG.Full.PreQ
open scoped ContDiff
open Complex Filter Topology
open Repair.Midpoint.Gauge (Shifts ForwardCommutes)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
variable {ι : Type} [Fintype ι] {T : Shifts ι} {h κ e μ : ℝ} {y : Phase ι} {ψ : Phase ι → ℂ}

variable {F C D : Phase ι → ℝ} {χ η : Phase ι → ι → ℝ}
open Repair.Midpoint.Gauge (generator)


def FirstClass (T : Shifts ι) (h e : ℝ) (F : Phase ι → ℝ) (y : Phase ι) : Prop :=
  ∀ a : ι → ℝ, poisson raiseOmega (gaussSum T h e a) F y = 0

def shiftD (T : Shifts ι) (h e : ℝ) (C : Phase ι → ℝ) (χ : Phase ι → ι → ℝ)
    (y : Phase ι) := C y - gaussSum T h e (χ y) y

theorem H_first (hc : ForwardCommutes T) (hh : h ≠ 0)
    (hF : DifferentiableAt ℝ (H T h κ e μ) y) :
    FirstClass T h e (H T h κ e μ) y := gaussSum_H hc hh hF

theorem first_iff : FirstClass T h e F y ↔
    ∀ a : ι → ℝ, fderiv ℝ F y (0,generator T h e y.2 a) = 0 := by
  unfold FirstClass
  apply forall_congr'
  intro a
  rw [skew_poisson skew_grid, neg_eq_zero, poisson, gaussSum_field]

theorem FirstClass.comp {P : Phase ι → Phase ι} (hP : DifferentiableAt ℝ P y)
    (hgen : ∀ a : ι → ℝ,
      fderiv ℝ P y (0,generator T h e y.2 a) = (0,generator T h e (P y).2 a))
    (hF : DifferentiableAt ℝ F (P y)) (f : FirstClass T h e F (P y)) :
    FirstClass T h e (F ∘ P) y := by
  apply first_iff.mpr
  intro a
  rw [fderiv_comp y hF hP, ContinuousLinearMap.comp_apply, hgen]
  exact first_iff.mp f a

theorem moving_gauss (hz : ∀ i, gaussSite T h e i y = 0) (hχ : DifferentiableAt ℝ χ y) :
    HasFDerivAt (fun z => gaussSum T h e (χ z) z)
      (fderiv ℝ (gaussSum T h e (χ y)) y) y := by
  let d := fun x => fderiv ℝ (gaussSite T h e x) y
  have E (x) := (gauss_smooth (y:=y) (n:=1) T h e x).differentiableAt one_ne_zero
  have constant : HasFDerivAt (gaussSum T h e (χ y))
      (∑ x, χ y x • d x) y :=
    HasFDerivAt.fun_sum fun x _ => (E x).hasFDerivAt.const_mul _
  rw [constant.fderiv]
  unfold gaussSum
  apply HasFDerivAt.fun_sum
  intro x _
  have P := (differentiableAt_pi.mp hχ x).hasFDerivAt.mul (E x).hasFDerivAt
  rw [hz x,zero_smul,add_zero] at P
  exact P

theorem shiftD_diff (hz : ∀ i, gaussSite T h e i y = 0)
    (hC : DifferentiableAt ℝ C y) (hχ : DifferentiableAt ℝ χ y) :
    HasFDerivAt (shiftD T h e C χ)
      (fderiv ℝ C y - fderiv ℝ (gaussSum T h e (χ y)) y) y :=
  hC.hasFDerivAt.sub (moving_gauss hz hχ)

theorem DH (hz : ∀ i, gaussSite T h e i y = 0)
    (hC : DifferentiableAt ℝ C y) (hχ : DifferentiableAt ℝ χ y)
    (f : FirstClass T h e F y) :
    poisson raiseOmega (shiftD T h e C χ) F y = poisson raiseOmega C F y := by
  rw [poisson,(shiftD_diff hz hC hχ).fderiv,sub_apply,
    show fderiv ℝ (gaussSum T h e (χ y)) y (field raiseOmega F y) = 0 from f _, sub_zero]
  rfl

theorem DG (hz : ∀ i, gaussSite T h e i y = 0)
    (hC : DifferentiableAt ℝ C y) (hχ : DifferentiableAt ℝ χ y)
    (c : FirstClass T h e C y) (a : ι → ℝ) :
    poisson raiseOmega (shiftD T h e C χ) (gaussSum T h e a) y = 0 := by
  rw [DH hz hC hχ (show FirstClass T h e (gaussSum T h e a) y from
    fun b => gaussSum_poisson T h e b a y), skew_poisson skew_grid, c a, neg_zero]

theorem shift_first (hz : ∀ i, gaussSite T h e i y = 0)
    (hC : DifferentiableAt ℝ C y) (hχ : DifferentiableAt ℝ χ y)
    (c : FirstClass T h e C y) : FirstClass T h e (shiftD T h e C χ) y := by
  intro a
  rw [skew_poisson skew_grid, DG hz hC hχ c a, neg_zero]

theorem DD (hz : ∀ i, gaussSite T h e i y = 0)
    (hC : DifferentiableAt ℝ C y) (hχ : DifferentiableAt ℝ χ y)
    (hD : DifferentiableAt ℝ D y) (hη : DifferentiableAt ℝ η y)
    (c : FirstClass T h e C y) (d : FirstClass T h e D y) :
    poisson raiseOmega (shiftD T h e C χ) (shiftD T h e D η) y = poisson raiseOmega C D y := by
  rw [DH hz hC hχ (shift_first hz hD hη d),skew_poisson skew_grid,
    DH hz hD hη c,← skew_poisson skew_grid]

#print axioms FirstClass.comp
#print axioms moving_gauss
#print axioms DH
#print axioms DG
#print axioms DD
end EMKG.Full.PreQ
