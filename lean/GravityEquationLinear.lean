import MatterKinematics
import PolarizedMatter
import MatterUniform

noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Explicit operator realizations on the three independent magnetic
coordinates. These linearity statements hold at every ambient jet. -/

theorem shear_add (e : ℝ) (φ : Plane) (x y : Input) :
    shear e φ (x+y) = shear e φ x + shear e φ y := by
  ext <;> simp [shear, chargedD] <;> ring

theorem raw_add (x y : Input) : raw (x+y) = raw x + raw y := by
  have eq (a b : Vec) : skewB (a+b) = skewB a + skewB b := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [skewB,add_comm]
  simp [raw,eq]

theorem raw_smul (t : ℝ) (x : Input) : raw (t • x) = t • raw x := by
  simp [raw,skew_smul]

theorem incidence_smul (ξ : Vec) (t : ℝ) (a : OJet) :
    incidence ξ (t • a) = t • incidence ξ a := by
  unfold incidence
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · funext i
    exact smul_comm _ _ _
  · funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · funext i
    fin_cases i <;> simp <;> ring

private theorem flux_add (κ e μ : ℝ) (j : OJet) (x y : Input) :
    fluxDerivative κ e μ j (x+y) = fluxDerivative κ e μ j x + fluxDerivative κ e μ j y := by
  apply odot_ext
  intro u
  simp only [fluxDerivative,raw_add,map_add,odot_add_left,represent_pair,add_apply]

private theorem flux_smul (κ e μ : ℝ) (j : OJet) (t : ℝ) (x : Input) :
    fluxDerivative κ e μ j (t • x) = t • fluxDerivative κ e μ j x := by
  apply odot_ext
  intro u
  simp only [fluxDerivative,raw_smul,map_smul,odot_smul_left,represent_pair,smul_apply,smul_eq_mul]

def principalLinear (κ e μ : ℝ) (j : OJet) (ξ : Vec) : Input →ₗ[ℝ] Input where
  toFun := principal κ e μ j ξ
  map_add' := by
    intro x y
    simp only [principal,flux_add,incidence_add,Prod.mk_add_mk,add_zero]
  map_smul' := by
    intro t x
    simp only [principal,flux_smul,incidence_smul,Prod.smul_mk,smul_zero,RingHom.id_apply]

@[simp] theorem principalLinear_apply (κ e μ : ℝ) (j : OJet) (ξ : Vec) (x : Input) :
    principalLinear κ e μ j ξ x = principal κ e μ j ξ x := rfl

def symmetrizerLinear (e μ : ℝ) (j : OJet) : Input →ₗ[ℝ] Input →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := symmetrizer e μ j x
    map_add' := by
      intro y z
      simp only [symmetrizer,fastForm,shear_add,embed_add,map_add,Prod.fst_add,Pi.add_apply,
        mul_add,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro t y
      simp only [symmetrizer,fastForm,shear_smul,embed_smul,map_smul,Prod.smul_fst,
        Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_add,Finset.mul_sum]
      exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring) }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change symmetrizer e μ j (x+y) z = symmetrizer e μ j x z + symmetrizer e μ j y z
    simp only [symmetrizer,fastForm,shear_add,embed_add,map_add,Prod.fst_add,Pi.add_apply,
      add_mul,Finset.sum_add_distrib,add_apply]
    ring
  map_smul' := by
    intro t x
    apply LinearMap.ext
    intro z
    change symmetrizer e μ j (t • x) z = t * symmetrizer e μ j x z
    simp only [symmetrizer,fastForm,shear_smul,embed_smul,map_smul,Prod.smul_fst,Pi.smul_apply,
      smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc]

@[simp] theorem symmetrizerLinear_apply (e μ : ℝ) (j : OJet) (x y : Input) :
    symmetrizerLinear e μ j x y = symmetrizer e μ j x y := rfl

theorem principal_linear (κ e μ : ℝ) (j : OJet) (ξ : Vec) :
    ∃ B : Input →ₗ[ℝ] Input, ∀ v, B v = principal κ e μ j ξ v :=
  ⟨principalLinear κ e μ j ξ, fun _ => rfl⟩

theorem symmetrizer_bilinear (e μ : ℝ) (j : OJet) :
    ∃ S : Input →ₗ[ℝ] Input →ₗ[ℝ] ℝ, ∀ u v, S u v = symmetrizer e μ j u v :=
  ⟨symmetrizerLinear e μ j, fun _ _ => rfl⟩

#print axioms principalLinear_apply
#print axioms symmetrizerLinear_apply
#print axioms principal_linear
#print axioms symmetrizer_bilinear
end EMKG.Full.MatterSymbol
