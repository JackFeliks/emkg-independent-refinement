import WaveCoefficient

/-! Extract all columns of the differential of each gauge driver coefficient.
The directions can themselves depend on the test and its first spatial jet. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.ADM
open Physical ConstraintContact Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

open Set Finset Filter
variable {κ e μ T : ℝ} {f : Fields} {u v c : Scalar}


namespace DriverWave

private theorem column (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) (L : V →ₗ[ℝ] GPoint) {W : Scalar → SpaceTime → V}
    (U : ∀ j : Fin 10, FirstOp (fun s z => W s z j)) :
    FirstOp (fun s z => coeffD κ f a z (L (W s z))) := by
  let b := EuclideanSpace.basisFun (Fin 10) ℝ
  have K (j) := (U j).mul_right (coeffD_test κ hf hp a (L (b j)))
  apply (FirstOp.sum K).congr
  intro s _ z
  have E : ∑ j, W s z j • b j = W s z := b.sum_repr (W s z)
  have D := congrArg (fun w => coeffD κ f a z (L w)) E
  simpa only [map_sum,map_smul,smul_eq_mul] using D

theorem coeff_X (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) {W : Scalar → SpaceTime → V}
    (U : ∀ j : Fin 10, FirstOp (fun s z => W s z j)) :
    FirstOp (fun s z => coeffD κ f a z (W s z,0,0)) :=
  column κ hf hp a (LinearMap.inl ℝ V (V × (Axis → V))) U

theorem coeff_P (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) {W : Scalar → SpaceTime → V}
    (U : ∀ j : Fin 10, FirstOp (fun s z => W s z j)) :
    FirstOp (fun s z => coeffD κ f a z (0,W s z,0)) :=
  column κ hf hp a ((LinearMap.inr ℝ V (V × (Axis → V))).comp
    (LinearMap.inl ℝ V (Axis → V))) U

theorem coeff_Y (κ : ℝ) (hf : RegularFields f) (hp : PeriodicFields f)
    (a : Option Axis) {W : Scalar → SpaceTime → Axis → V}
    (U : ∀ i j, FirstOp (fun s z => W s z i j)) :
    FirstOp (fun s z => coeffD κ f a z (0,0,W s z)) := by
  let L : (Axis → V) →ₗ[ℝ] GPoint := (LinearMap.inr ℝ V (V × (Axis → V))).comp
    (LinearMap.inr ℝ V (Axis → V))
  let I (i : Axis) := LinearMap.single ℝ (fun _ : Axis => V) i
  have K (i : Axis) := column κ hf hp a (L.comp (I i)) (W:=fun s z => W s z i) (U i)
  apply (FirstOp.sum K).congr
  intro s _ z
  have E : ∑ i, I i (W s z i) = W s z := by
    funext j
    simp [I,Finset.sum_apply,Pi.single_apply]
  have D := congrArg (fun w => coeffD κ f a z (L w)) E
  simp only [map_sum] at D
  exact D

#print axioms coeff_X
#print axioms coeff_P
#print axioms coeff_Y

end DriverWave
end EMKG.Full.Geometry.Charged.Jets.ADM
