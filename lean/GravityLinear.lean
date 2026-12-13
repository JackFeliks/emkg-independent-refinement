import GravitySymbol

/-! Linear realization on the full gravitational input space,
including inputs outside the curl-compatible subspace. -/
noncomputable section
namespace EMKG.Full.GravitySymbol
open Physical
open Repair.JetVariation (reduced)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 250000

def changeLinear (κ : ℝ) (X : V) : Input →ₗ[ℝ] Input where
  toFun := change κ X
  map_add' u v := by
    refine Prod.ext ?_ rfl
    simp only [change,reduceData,reduced,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    refine Prod.ext ?_ rfl
    simp only [change,reduceData,reduced,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      map_smul,RingHom.id_apply,smul_add,Finset.smul_sum]

def restoreLinear (κ : ℝ) (X : V) : Input →ₗ[ℝ] Input where
  toFun := restore κ X
  map_add' u v := by
    refine Prod.ext ?_ rfl
    simp only [restore,recover,gaugeTerm,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      Finset.sum_add_distrib,add_sub_add_comm,smul_add]
  map_smul' c u := by
    refine Prod.ext ?_ rfl
    simp only [restore,recover,gaugeTerm,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      map_smul,RingHom.id_apply,← Finset.smul_sum,← smul_sub]
    rw [smul_comm]

def rayLinear (κ : ℝ) (X : V) (ξ : I → ℝ) : Input →ₗ[ℝ] Input where
  toFun := ray κ X ξ
  map_add' u v := by
    refine Prod.ext ?_ ?_
    · simp only [ray,divergence,Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add,
        Finset.sum_add_distrib]
      abel
    · funext i
      simp only [ray,Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add]
      abel
  map_smul' c u := by
    refine Prod.ext ?_ ?_
    · simp only [ray,divergence,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,
        smul_add,Finset.smul_sum]
      simp_rw [smul_comm (ξ _) c,smul_comm ((wave κ).c _ _ X) c,
        smul_comm (advection κ X ξ) c]
    · funext i
      simp only [ray,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_add]
      rw [smul_comm (ξ i) c,smul_comm (advection κ X ξ) c]

def principalLinear (κ : ℝ) (X : V) (ξ : I → ℝ) : Input →ₗ[ℝ] Input :=
  (restoreLinear κ X).comp ((rayLinear κ X ξ).comp (changeLinear κ X))

@[simp] theorem principalLinear_apply (κ : ℝ) (X : V) (ξ : I → ℝ) (v : Input) :
    principalLinear κ X ξ v = principal κ X ξ v := rfl

private def energyLinear (κ : ℝ) (X : V) (u : Input) : Input →ₗ[ℝ] ℝ where
  toFun := energy κ X u
  map_add' v w := by
    simp only [energy,speedForm,Prod.fst_add,Prod.snd_add,Pi.add_apply,inner_add_right,
      mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [energy,speedForm,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,real_inner_smul_right,
      RingHom.id_apply,smul_eq_mul,mul_add,Finset.mul_sum]
    simp_rw [mul_left_comm ((wave κ).c _ _ X) c]

private def rightLinear (κ : ℝ) (X : V) (u : Input) : Input →ₗ[ℝ] ℝ :=
  (energyLinear κ X (change κ X u)).comp (changeLinear κ X)

def symmetrizerLinear (κ : ℝ) (X : V) : Input →ₗ[ℝ] Input →ₗ[ℝ] ℝ where
  toFun := rightLinear κ X
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change symmetrizer κ X (u+v) w = symmetrizer κ X u w + symmetrizer κ X v w
    rw [symmetrizer_symmetric κ X (u+v) w,symmetrizer_symmetric κ X u w,
      symmetrizer_symmetric κ X v w]
    exact map_add (rightLinear κ X w) u v
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    change symmetrizer κ X (c • u) w = c • symmetrizer κ X u w
    rw [symmetrizer_symmetric κ X (c • u) w,symmetrizer_symmetric κ X u w]
    exact map_smul (rightLinear κ X w) c u

@[simp] theorem symmetrizerLinear_apply (κ : ℝ) (X : V) (u v : Input) :
    symmetrizerLinear κ X u v = symmetrizer κ X u v := rfl

theorem principal_linear (κ : ℝ) (X : V) (ξ : I → ℝ) :
    ∃ A : Input →ₗ[ℝ] Input, ∀ v, A v = principal κ X ξ v :=
  ⟨principalLinear κ X ξ,principalLinear_apply κ X ξ⟩

theorem symmetrizer_bilinear (κ : ℝ) (X : V) :
    ∃ M : Input →ₗ[ℝ] Input →ₗ[ℝ] ℝ, ∀ u v, M u v = symmetrizer κ X u v :=
  ⟨symmetrizerLinear κ X,symmetrizerLinear_apply κ X⟩

#print axioms principalLinear_apply
#print axioms symmetrizerLinear_apply
#print axioms principal_linear
#print axioms symmetrizer_bilinear
end EMKG.Full.GravitySymbol
