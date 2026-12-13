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

open GravitySymbol (change restore principal ray energy advection divergence symmetrizer)
open Repair.JetVariation (principal_cancel shift_velocity reduced)

/-! The three differentiated spatial rows need only satisfy the joint
curl equations. Individual rows need not satisfy rank-one compatibility. -/

def assembled (κ : ℝ) (X : V) (D : I → Input) : Input :=
  (∑ i, fluxD (coeff κ) X (D i).1 (D i).2 i,
    fun i => velocity (coeff κ) X (D i).1 (D i).2)

private theorem change_sum (κ : ℝ) (X : V) (D : I → Input) :
    change κ X (∑ i, D i) = ∑ i, change κ X (D i) := by
  let L : Input →+ Input := {
    toFun := change κ X
    map_zero' := by simp [change, reduceData, reduced]
    map_add' := by
      intro x y
      simp only [change, reduceData, reduced, Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
        Finset.sum_add_distrib,Prod.mk_add_mk]
      congr 1
      abel }
  exact map_sum L D _

private theorem ray_axis (κ : ℝ) (X : V) (i : I) (x : Input) :
    GravitySymbol.ray κ X (axis i) x = ((wave κ).β i X • x.1 + ∑ j, (wave κ).c i j X • x.2 j,
      fun k => (if i = k then x.1 else 0) + (wave κ).β i X • x.2 k) := by
  simp [GravitySymbol.ray,advection,axis,divergence,ite_smul,mul_ite,smul_ite,Finset.sum_ite_irrel]

theorem assembled_principal (κ : ℝ) (X : V) (hκ : κ ≠ 0) (hp : (q X).PosDef) (hn : 0 < N X)
    (D : I → Input) (curl : ∀ i j, (D i).2 j = (D j).2 i) :
    assembled κ X D = ∑ i, principal κ X (axis i) (D i) := by
  have mx := physical_match κ X hκ hp hn
  suffices eq : change κ X (assembled κ X D) =
      change κ X (∑ i, principal κ X (axis i) (D i)) by
    simpa only [GravitySymbol.restore_change κ X hκ hp hn] using congrArg (restore κ X) eq
  rw [change_sum]
  simp only [principal,GravitySymbol.change_restore κ X hκ hp hn,ray_axis]
  apply Prod.ext
  · have law := principal_cancel mx (fun i => (D i).1) (fun i => (D i).2) curl
    simp only [change,reduceData,assembled,reduced,map_sum,Prod.fst_sum,Finset.sum_add_distrib]
    simpa only [reduced,Finset.sum_add_distrib] using law
  · funext i
    simp only [change,reduceData,assembled,Prod.snd_sum,Finset.sum_apply,Finset.sum_add_distrib]
    rw [shift_velocity mx,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    simp only [curl i]

#print axioms assembled_principal
end EMKG.Full.GravityEquation
