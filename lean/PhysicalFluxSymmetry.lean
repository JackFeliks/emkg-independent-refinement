import MatterRestriction
import MatterIncidence

/-! Symmetry in the moving positive form, with both gravitational and
matter backgrounds free to vary from point to point. -/
noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

def symmetrizer (e μ : ℝ) (j : OJet) (x y : Input) : ℝ :=
  (∑ i, x.1 i * y.1 i) + fastForm e μ j (shear e j.2.1.1 x) (shear e j.2.1.1 y)

def fluxDerivative (κ e μ : ℝ) (j : OJet) (x : Input) :=
  represent (hess (continuumDensity κ e μ) j (raw x))

def principal (κ e μ : ℝ) (j : OJet) (ξ : Vec) (x : Input) : Input :=
  (0,incidence ξ (fluxDerivative κ e μ j x))

theorem symmetrizer_symmetric (e μ : ℝ) (j : OJet) (hj : regular j) (x y : Input) :
    symmetrizer e μ j x y = symmetrizer e μ j y x := by
  unfold symmetrizer
  rw [fast_symm _ _ _ hj]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem symmetrizer_positive (e μ : ℝ) (j : OJet) (hq : (q j.1.1).PosDef) (hn : 0 < N j.1.1)
    (ht : Timelike j.1.1) {x : Input} (hx : x ≠ 0) : 0 < symmetrizer e μ j x x := by
  have hp : 0 ≤ ∑ i, x.1 i * x.1 i := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases hv : shear e j.2.1.1 x = 0
  · have hnz : x.1 ≠ 0 := by
      intro h
      rw [show x = (0,x.2) from Prod.ext h rfl, shear_zero] at hv
      exact hx (Prod.ext h hv)
    have ps : 0 < ∑ i, x.1 i * x.1 i := by
      refine hp.lt_of_ne (fun he => hnz ?_)
      funext i
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_self_nonneg (x.1 j))).mp he.symm i (Finset.mem_univ _))
    have z : embed 0 = 0 := by
      simp [embed,fast,liftJet,raw,skewB]
      rfl
    unfold symmetrizer fastForm
    rw [hv,z,map_zero]
    simpa using ps
  · exact add_pos_of_nonneg_of_pos hp (fast_positive e μ j hq hn ht hv)

theorem principal_symmetric (κ e μ : ℝ) (j : OJet) (hj : regular j)
    (ξ : Vec) (x y : Input) :
    symmetrizer e μ j x (principal κ e μ j ξ y) =
      symmetrizer e μ j y (principal κ e μ j ξ x) := by
  have h := incidence_symmetric ξ (fluxDerivative κ e μ j x) (fluxDerivative κ e μ j y)
  simp only [symmetrizer,principal,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,shear_zero]
  rw [← fast_restriction κ _ _ _ hj, ← fast_restriction κ _ _ _ hj]
  simpa only [fluxDerivative,represent_pair] using h

#print axioms symmetrizer_symmetric
#print axioms symmetrizer_positive
#print axioms principal_symmetric
end EMKG.Full.MatterSymbol

