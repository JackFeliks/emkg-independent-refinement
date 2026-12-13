import HyperBase

/-! The two gravitational flux blocks are the true Hessian in the
momentum and spatial gradient slots. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

open Repair.JetVariation (velocity fluxD reduced)

def gAction (κ : ℝ) (X : V) (u : Grav) : Grav :=
  (velocity (coeff κ) X u.1 u.2, fluxD (coeff κ) X u.1 u.2)

theorem gAction_add (κ : ℝ) (X : V) (u v : Grav) :
    gAction κ X (u + v) = gAction κ X u + gAction κ X v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [gAction,velocity,fluxD,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      sum_add_distrib]
    abel

theorem gAction_smul (κ : ℝ) (X : V) (t : ℝ) (u : Grav) :
    gAction κ X (t • u) = t • gAction κ X u := by
  refine Prod.ext ?_ (funext fun i => ?_)
  all_goals
    simp only [gAction,velocity,fluxD,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,
      smul_sum,smul_add]

def gFibre (u : Grav) : Fibre := (u.1,u.2,0)

private theorem gf (u : Grav) : gFibre u = inP u.1 + ∑ i, inY i (u.2 i) := by
  rw [sum_inY]
  change (u.1,u.2,0) = (u.1,0,0) + ((0,u.2,0) : Fibre)
  simp

theorem gAction_hessian (κ : ℝ) (hd : 0 < (q X).det) (hn : 0 < N X) (u v : Grav) :
    gd (gAction κ X u) v = fibreHessian κ X (gFibre v) (gFibre u) := by
  rw [gd_comm, gf v,gf u]
  have F : fibreHessian κ X (∑ i, inY i (v.2 i)) =
      ∑ i, fibreHessian κ X (inY i (v.2 i)) := map_sum _ _ _
  simp only [gd,gAction,velocity,fluxD,coeff,inner_add_right,inner_sum,
    block_adjoint _ _ κ X hd hn,inner_block,map_add,add_apply,F,_root_.sum_apply,map_sum,
    sum_add_distrib]
  rw [sum_comm (f:=fun i j => fibreHessian κ X (inY i (v.2 i)) (inY j (u.2 j)))]
  ring

theorem gAction_symm (κ : ℝ) (hd : 0 < (q X).det) (hn : 0 < N X) (u v : Grav) :
    gd (gAction κ X u) v = gd (gAction κ X v) u := by
  rw [gAction_hessian κ hd hn,gAction_hessian κ hd hn,hessian_symm κ X hd hn]

theorem gAction_value (κ : ℝ) (hd : 0 < (q X).det) (hn : 0 < N X) (u : Grav) :
    gd (gAction κ X u) u = 2 * (kinetic κ X u.1 + curvature κ X u.2 +
      transport X u.1 u.2 + driver κ X u.1 u.2) := by
  rw [gAction_hessian κ hd hn,hessian_recovers κ X hd hn]
  have H : repair κ X 0 = 0 := by simp [repair,L,q,N,shift]
  simp only [fibreDensity,gFibre,gravity,H,add_zero]

#print axioms gAction_value
end EMKG.Full.Geometry.Charged.Jets.Hyper
