import WavePrincipal
import WaveAdjoint
import WaveResponse
import WaveCombine

/-! No assumption about the principal symbol of the secondary defects. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets
open Set Filter Physical Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff Topology Matrix
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

namespace ADM
open ConstraintContact
variable {κ e μ T : ℝ} {f : Fields}

open Gowdy

open scoped RealInnerProductSpace
variable {s : Scalar} {b : Axis → Scalar}

open DriverWave

theorem wave_tested (hk : κ ≠ 0) (he : e ≠ 0) (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0)
    (a : Option Axis) (S : Test s) (t : ℝ) (ht : t ∈ Icc 0 T) :
    spatialIntegral (fun z => s z * defect κ e μ f a z) t =
    -spatialIntegral (fun z => prim f a z * lap f s z +
      ∑ b, prim f b z * remOp κ e μ f a b s z) t := by
  rw [defect_symp hk he hf hp law G a S t ht,symp_diff κ e μ hf hp a S t]
  apply congrArg Neg.neg
  apply equal_slice
  intro x
  simp only [remOp,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem hamiltonian_defects (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0) :
    StrongSubsidiary κ e μ f T := by
  intro a
  exact lower_from_pairing ht hf hp a (defect_test κ e μ hf hp a)
    (remOp κ e μ f a) (rem_first hk e μ hf hp a)
    (fun _ S => wave_tested hk he hf hp law G a S)

theorem hamiltonian_wave (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f)
    (law : VariationalLaw κ e μ T f) (G : ∀ x, continuumGauss e f (0,x)=0) :
    WaveSystem f T :=
  combine_wave hk ht hf ((variational_iff κ e μ f hf hp T).mp law)
    (hamiltonian_defects hk he ht hf hp law G)

#print axioms hamiltonian_defects
#print axioms hamiltonian_wave

end ADM

end EMKG.Full.Geometry.Charged.Jets
