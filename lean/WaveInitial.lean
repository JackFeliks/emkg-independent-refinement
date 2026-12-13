import WaveBoundCalc
/-! The wave data vanish directly from the primary Hamilton equations.
Only constraint values on the initial slice enter this step. -/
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


theorem wave_cauchy_data (hk : κ ≠ 0) (he : e ≠ 0) (ht : 0 < T)
    (hf : RegularFields f) (hp : PeriodicFields f) (law : VariationalLaw κ e μ T f)
    (G : ∀ x, continuumGauss e f (0,x)=0)
    (init : ∀ x, gravityZero κ e μ f (0,x) ∧ primaryZero f (0,x)) :
    ∀ a, ∀ x : Spatial, prim f a (0,x) = 0 ∧ adv f (prim f a) (0,x) = 0 := by
  have P (x) := (init x).2
  have E := instant_of_law he hf hp law G 0 ⟨le_rfl,ht.le⟩
  have V (a : Option Axis) (x : Spatial) : prim f a (0,x) = 0 := by
    cases a with
    | none => exact (P x).1
    | some i => exact (P x).2 i
  have D (a : Option Axis) (x : Spatial) : dt (prim f a) (0,x) = 0 := by
    cases a with
    | none =>
      obtain ⟨r,R,J⟩ := lapse_mod_driver (e:=e) (μ:=μ) hk hf
      simp only [prim,J 0 E x,(driver_slice hf P R).2 x,H,(init x).1.1,mul_zero,add_zero]
    | some i =>
      obtain ⟨r,R,J⟩ := shift_mod_driver (e:=e) (μ:=μ) hk hf i
      simp only [prim,J 0 E x,(driver_slice hf P R).2 x,M,(init x).1.2 i,mul_zero,add_zero]
  intro a x
  have X (i : Axis) : dx (prim f a) i (0,x) = 0 := by
    rw [dx,spatial_trace (prim_test hf hp a).left (hg:=contDiff_const (c:=(0:ℝ))) (V a)]
    simp [spatialD]
  refine ⟨V a x,?_⟩
  simp only [adv,D,X,mul_zero,Finset.sum_const_zero,sub_zero]

#print axioms wave_cauchy_data

end ADM

end EMKG.Full.Geometry.Charged.Jets
