import PhysicalTangentLinear

/-! The smooth compatible slices contain zero and are closed under
addition and multiplication by a real constant. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Full Full.CoupledSymbol Full.GravityEquation Full.PositiveStep Physical
open scoped ContDiff Real
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576


namespace DerivativeProbe
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem observedD_zero (L : State →ₗ[ℝ] E) (i : Fin 3) (x : Spatial) :
    observedD 0 L i x = 0 := by
  simp [observedD]

theorem observedD_add (u v : Spatial → State) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (L : State →ₗ[ℝ] E) (i : Fin 3) (x : Spatial) :
    observedD (u+v) L i x = observedD u L i x + observedD v L i x := by
  have du := ((observed_smooth u hu L).differentiable (by simp) x).hasFDerivAt
  have dv := ((observed_smooth v hv L).differentiable (by simp) x).hasFDerivAt
  simp only [observedD,Pi.add_apply,map_add]
  exact congrArg (fun A : Spatial →L[ℝ] E => A (Pi.single i (1:ℝ))) (du.add dv).fderiv

theorem observedD_smul (a : ℝ) (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (L : State →ₗ[ℝ] E) (i : Fin 3) (x : Spatial) :
    observedD (a • u) L i x = a • observedD u L i x := by
  have du := ((observed_smooth u hu L).differentiable (by simp) x).hasFDerivAt
  simp only [observedD,Pi.smul_apply,map_smul]
  exact congrArg (fun A : Spatial →L[ℝ] E => A (Pi.single i (1:ℝ))) (du.const_smul a).fderiv

end DerivativeProbe

open DerivativeProbe

theorem compatible_zero : Compatible (freeze (0 : Spatial → State)) := by
  apply (iff_compatible 0 contDiff_const).mpr
  constructor <;> intro i x <;> simp only [observedD_zero,Pi.zero_apply,map_zero,sub_zero]

theorem compatible_add (u v : Spatial → State) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (cu : Compatible (freeze u)) (cv : Compatible (freeze v)) :
    Compatible (freeze (u + v)) := by
  have h := (iff_compatible u hu).mp cu
  have k := (iff_compatible v hv).mp cv
  apply (iff_compatible (u+v) (hu.add hv)).mpr
  constructor
  · intro i x
    rw [observedD_add u v hu hv,h.gravity,k.gravity,Pi.add_apply,map_add]
  · intro i x
    rw [observedD_add u v hu hv,h.scalarField,k.scalarField,Pi.add_apply,map_add]
  · intro i x
    rw [observedD_add u v hu hv,observedD_add u v hu hv,Pi.add_apply,map_add,
      ← h.curl,← k.curl,sub_add_sub_comm]

theorem compatible_smul (a : ℝ) (u : Spatial → State) (hu : ContDiff ℝ ∞ u)
    (cu : Compatible (freeze u)) : Compatible (freeze (a • u)) := by
  have h := (iff_compatible u hu).mp cu
  apply (iff_compatible (a • u) (contDiff_const.smul hu)).mpr
  constructor
  · intro i x
    rw [observedD_smul a u hu,h.gravity,Pi.smul_apply,map_smul]
  · intro i x
    rw [observedD_smul a u hu,h.scalarField,Pi.smul_apply,map_smul]
  · intro i x
    rw [observedD_smul a u hu,observedD_smul a u hu,← smul_sub,h.curl,Pi.smul_apply,map_smul]

#print axioms compatible_zero
#print axioms compatible_add
#print axioms compatible_smul
end EMKG.Uniform.Torus.Family
