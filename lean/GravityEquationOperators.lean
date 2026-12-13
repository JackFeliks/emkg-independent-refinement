import GravityLinear
import GravityEquationLinear
import CoupledSymbol

noncomputable section
namespace EMKG.Full.CoupledSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Coordinate-free coefficient operators on the whole physical state.
No sign or regularity hypotheses enter the two linearity proofs. -/

def BLinear (κ e μ : ℝ) (j : OJet) (ξ : I → ℝ) : State →ₗ[ℝ] State where
  toFun x := (0,GravitySymbol.principalLinear κ j.1.1 ξ x.2.1,
    MatterSymbol.principalLinear κ e μ j ξ x.2.2)
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk,add_zero]
  map_smul' := by
    intro c x
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Prod.smul_mk,smul_zero,RingHom.id_apply]

@[simp] theorem BLinear_apply (κ e μ : ℝ) (j : OJet) (ξ : I → ℝ) (v : State) :
    BLinear κ e μ j ξ v = B κ e μ j ξ v := rfl

private def expression (κ e μ : ℝ) (j : OJet) (u v : State) : ℝ :=
  inner ℝ u.1 v.1 + GravitySymbol.symmetrizerLinear κ j.1.1 u.2.1 v.2.1 +
    MatterSymbol.symmetrizerLinear e μ j u.2.2 v.2.2

def SLinear (κ e μ : ℝ) (j : OJet) : State →ₗ[ℝ] State →ₗ[ℝ] ℝ where
  toFun u := {
    toFun := expression κ e μ j u
    map_add' := by
      intro v w
      simp only [expression,Prod.fst_add,Prod.snd_add,map_add,inner_add_right]
      ring
    map_smul' := by
      intro c v
      simp only [expression,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_right,
        RingHom.id_apply,smul_eq_mul,mul_add] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change expression κ e μ j (u+v) w = expression κ e μ j u w + expression κ e μ j v w
    simp only [expression,Prod.fst_add,Prod.snd_add,map_add,inner_add_left,LinearMap.add_apply]
    ring
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro w
    change expression κ e μ j (c • u) w = c * expression κ e μ j u w
    simp only [expression,Prod.smul_fst,Prod.smul_snd,map_smul,real_inner_smul_left,
      LinearMap.smul_apply,smul_eq_mul,mul_add]

@[simp] theorem SLinear_apply (κ e μ : ℝ) (j : OJet) (u v : State) :
    SLinear κ e μ j u v = S κ e μ j u v := rfl

theorem B_linear (κ e μ : ℝ) (j : OJet) (ξ : I → ℝ) :
    ∃ L : State →ₗ[ℝ] State, ∀ v, L v = B κ e μ j ξ v :=
  ⟨BLinear κ e μ j ξ, fun _ => rfl⟩

theorem S_bilinear (κ e μ : ℝ) (j : OJet) :
    ∃ L : State →ₗ[ℝ] State →ₗ[ℝ] ℝ, ∀ u v, L u v = S κ e μ j u v :=
  ⟨SLinear κ e μ j, fun _ _ => rfl⟩

#print axioms BLinear_apply
#print axioms SLinear_apply
#print axioms B_linear
#print axioms S_bilinear
end EMKG.Full.CoupledSymbol
