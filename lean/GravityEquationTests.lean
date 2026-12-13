import GravityEquation

noncomputable section
namespace EMKG.Full.GravityEquation
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open MatterSymbol (regular smooth_density jet_regular axis flux_direction)
open GravitySymbol (Input)
open Repair.JetVariation (velocity fluxD)
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-! Coordinate tests of the continuum variations. The momentum and
derivative slots recover exactly the operators used by the physical
principal cancellation. -/

def onlyP (v : V) := embed (v,0)
def onlyY (i : I) (v : V) := embed (0,Pi.single i v)

theorem testX (l : OJet →L[ℝ] ℝ) (v : V) : ⟪v,(represent l).1.1⟫ = l (onlyX v) := by
  rw [real_inner_comm,← represent_pair]
  simp [odot,onlyX,dot]

theorem testP (l : OJet →L[ℝ] ℝ) (v : V) : ⟪v,(represent l).1.2.1⟫ = l (onlyP v) := by
  rw [real_inner_comm,← represent_pair]
  simp [odot,onlyP,embed,dot]

theorem testY (l : OJet →L[ℝ] ℝ) (i : I) (v : V) :
    ⟪v,(represent l).1.2.2.1 i⟫ = l (onlyY i v) := by
  rw [real_inner_comm,← represent_pair]
  simp [odot,onlyY,embed,dot,Pi.single_apply,apply_ite]

private theorem extend_eq (x : Input) : extend x = inP x.1 + ∑ i, inY i (x.2 i) := by
  rw [sum_inY]
  change _ = (x.1,0,0) + ((0,x.2,0):Fibre)
  simp [extend]

theorem test_velocity (κ : ℝ) (X : V) (x : Input) (v : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ⟪v,velocity (coeff κ) X x.1 x.2⟫ = fibreHessian κ X (extend x) (extend (v,0)) := by
  rw [hessian_symm κ X hd hn,extend_eq x]
  change _ = fibreHessian κ X (inP v) _
  simp only [velocity,coeff,inner_add_right,inner_sum,inner_block,map_add,map_sum]

theorem test_flux (κ : ℝ) (X : V) (x : Input) (i : I) (v : V)
    (hd : 0 < (q X).det) (hn : 0 < N X) :
    ⟪v,fluxD (coeff κ) X x.1 x.2 i⟫ =
      fibreHessian κ X (extend x) (extend (0,Pi.single i v)) := by
  rw [hessian_symm κ X hd hn,extend_eq x]
  change _ = fibreHessian κ X (inY i v) _
  simp only [fluxD,coeff,block_adjoint _ _ κ X hd hn,inner_add_right,inner_sum,inner_block,
    map_add,map_sum]

def low (κ e μ : ℝ) (j : OJet) (d : V) :=
  represent (hess (continuumDensity κ e μ) j (onlyX d))

theorem momentum_split (κ e μ : ℝ) (j u : OJet) (hj : regular j) :
    (represent (hess (continuumDensity κ e μ) j u)).1.2.1 =
      (low κ e μ j u.1.1).1.2.1 + velocity (coeff κ) j.1.1 (project u).1 (project u).2 := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_add_right,low,testP,testP,test_velocity _ _ _ _ hj.1 hj.2]
  exact hessian_split κ e μ j u hj (v,0)

theorem spatial_split (κ e μ : ℝ) (j u : OJet) (hj : regular j) (i : I) :
    (represent (hess (continuumDensity κ e μ) j u)).1.2.2.1 i =
      (low κ e μ j u.1.1).1.2.2.1 i + fluxD (coeff κ) j.1.1 (project u).1 (project u).2 i := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_add_right,low,testY,testY,test_flux _ _ _ _ _ hj.1 hj.2]
  exact hessian_split κ e μ j u hj (0,Pi.single i v)

#print axioms testX
#print axioms testP
#print axioms testY
#print axioms test_velocity
#print axioms test_flux
#print axioms momentum_split
#print axioms spatial_split
end EMKG.Full.GravityEquation
