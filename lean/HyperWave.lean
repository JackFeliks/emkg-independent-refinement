import HyperGravity
import Recovery
import Ellipticity

/-! Positive principal wave form and an invertible linear change in the
gravitational momentum. The coefficient K is indefinite. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


def liftG (κ : ℝ) (X : V) (u : Grav) : Grav :=
  (Repair.JetVariation.reduced (coeff κ) (wave κ) X u.1 u.2,u.2)

def backG (κ : ℝ) (X : V) (u : Grav) : Grav :=
  (recover κ (X,u.1,u.2),u.2)

theorem back_lift (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X) (u : Grav) :
    backG κ X (liftG κ X u) = u :=
  Prod.ext (recover_reduced κ X u.1 u.2 hq hn (physical_match κ X hk hq hn)) rfl

theorem lift_back (hk : κ ≠ 0) (hq : (q X).PosDef) (hn : 0 < N X) (u : Grav) :
    liftG κ X (backG κ X u) = u := by
  refine Prod.ext ?_ rfl
  simp only [liftG,backG,recover,Repair.JetVariation.reduced,map_smul,
    (physical_match κ X hk hq hn).repair,inv_smul_smul₀ (diagonal_speed_pos κ X hq hn 0).ne',
    gaugeTerm,sub_add_cancel]

def speed (X : V) (i j : Axis) := N X^2 * inv X i j

theorem speed_symm (X : V) (i j : Axis) : speed X i j = speed X j i :=
  wave_symmetric 1 X i j

def gEnergy (X : V) (u v : Grav) : ℝ :=
  ⟪u.1,v.1⟫ + ∑ i, ∑ j, speed X i j * ⟪u.2 i,v.2 j⟫

theorem gEnergy_symm (X : V) (u v : Grav) : gEnergy X u v = gEnergy X v u := by
  unfold gEnergy
  rw [sum_comm]
  simp only [speed_symm,real_inner_comm]

theorem gEnergy_decompose (X : V) (u : Grav) :
    gEnergy X u u = ⟪u.1,u.1⟫ +
      ∑ a : Fin 10, quadratic X (fun i => u.2 i a) := by
  unfold gEnergy
  congr 1
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Finset.mul_sum,speed,quadratic]
  rw [sum_comm (f:=fun a i => ∑ j, N X ^ 2 * inv X i j * u.2 i a * u.2 j a)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_assoc,mul_comm]

theorem gEnergy_nonneg (hq : (q X).PosDef) (hn : 0 < N X) (u : Grav) :
    0 ≤ gEnergy X u u ∧ (gEnergy X u u = 0 → u = 0) := by
  have P (a : Fin 10) : 0 ≤ quadratic X (fun i => u.2 i a) := by
    by_cases h : (fun i => u.2 i a) = (0 : Spatial)
    · rw [h]; simp [quadratic]
    exact (quadratic_pos _ _ hq hn h).le
  rw [gEnergy_decompose]
  have U := real_inner_self_nonneg (x:=u.1)
  have L := sum_nonneg (s:=univ) (fun a _ => P a)
  refine ⟨add_nonneg U L,fun h => ?_⟩
  obtain ⟨z,k⟩ := (add_eq_zero_iff_of_nonneg U L).mp h
  refine Prod.ext (inner_self_eq_zero.mp z) ?_
  funext i
  ext a
  have H := (sum_eq_zero_iff_of_nonneg (fun a _ => P a)).mp k a (mem_univ _)
  have E : (fun j => u.2 j a) = (0 : Spatial) := by
    by_contra b
    exact (quadratic_pos _ _ hq hn b).ne' H
  exact congrFun E i

def drift (X : V) (ξ : Spatial) : ℝ := ∑ i, shift X i * ξ i

def gSymbol (X : V) (ξ : Spatial) (u : Grav) : Grav :=
  (drift X ξ • u.1 + ∑ i, ∑ j, (speed X i j * ξ i) • u.2 j,
    fun j => drift X ξ • u.2 j + ξ j • u.1)

theorem gSymbol_symm (X : V) (ξ : Spatial) (u v : Grav) :
    gEnergy X (gSymbol X ξ u) v = gEnergy X u (gSymbol X ξ v) := by
  simp only [gEnergy,gSymbol,inner_add_left,inner_add_right,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => speed X i j * (ξ j * ⟪u.2 i,v.1⟫))]
  simp only [speed_symm,mul_assoc]
  ring

#print axioms back_lift
#print axioms gSymbol_symm
#print axioms gEnergy_nonneg
end EMKG.Full.Geometry.Charged.Jets.Hyper
