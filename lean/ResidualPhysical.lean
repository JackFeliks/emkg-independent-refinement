import FlowRegular

/-! Exact first-order decomposition on the spatial chart. No
compatibility or solution assumption enters these identities. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical (q N)
open GravityEquation (rebuild coupledSource)
variable {u v : Spatial → State} {κ e m : ℝ}

def principalAction (κ e m : ℝ) (u v : Spatial → State) (x : Spatial) : State :=
  ∑ d, BLinear κ e m (rebuild (u x)) (MatterSymbol.axis d)
    (fderiv ℝ v x (Pi.single d (1:ℝ)))

def sourceDefect (κ e m : ℝ) (u v : Spatial → State) (x : Spatial) : State :=
  coupledSource κ e m (rebuild (u x)) - coupledSource κ e m (rebuild (v x))

def symbolDefect (κ e m : ℝ) (u v : Spatial → State) (x : Spatial) : State :=
  ∑ d, (BLinear κ e m (rebuild (u x)) (MatterSymbol.axis d) -
          BLinear κ e m (rebuild (v x)) (MatterSymbol.axis d))
    (fderiv ℝ v x (Pi.single d (1:ℝ)))

def transportDefect (κ e m : ℝ) (u v : Spatial → State) : Spatial → State :=
  principalAction κ e m u (u-v)

theorem symbolDefect_eq (κ e m : ℝ) (u v : Spatial → State) :
    symbolDefect κ e m u v = principalAction κ e m u v - principalAction κ e m v v := by
  funext x
  simp only [symbolDefect,principalAction,LinearMap.sub_apply,Finset.sum_sub_distrib,Pi.sub_apply]

theorem transportDefect_eq (κ e m : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    transportDefect κ e m u v = principalAction κ e m u u - principalAction κ e m u v := by
  funext x
  have du := hu.differentiable (by simp) x
  have dv := hv.differentiable (by simp) x
  simp only [transportDefect,principalAction,fderiv_sub du dv,_root_.sub_apply,
    map_sub,Finset.sum_sub_distrib,Pi.sub_apply]

theorem spatial_residual (κ e m : ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    spatialRhs κ e m u - spatialRhs κ e m v =
      sourceDefect κ e m u v + symbolDefect κ e m u v + transportDefect κ e m u v := by
  rw [symbolDefect_eq,transportDefect_eq κ e m hu hv]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,spatialRhs,sourceDefect,principalAction]
  abel

theorem principalAction_smooth (κ e m : ℝ) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef) (hn : ∀ x, 0 < N (rebuild (u x)).1.1)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (principalAction κ e m u v) := by
  let b := Module.finBasis ℝ State
  refine ContDiff.sum fun d _ => ?_
  let T (x : Spatial) := BLinear κ e m (rebuild (u x)) (MatterSymbol.axis d)
  let w (x : Spatial) := fderiv ℝ v x (Pi.single d (1:ℝ))
  have hw : ContDiff ℝ ∞ w := (contDiff_infty_iff_fderiv.mp hv).2.clm_apply contDiff_const
  have he (x : Spatial) : T x (w x) = ∑ j, b.coord j (w x) • T x (b j) := by
    conv => lhs; rw [← b.sum_repr (w x),map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have ht (j) : ContDiff ℝ ∞ (fun x => T x (b j)) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have h := (principal_smooth_at κ e m (MatterSymbol.axis d) (b j)
      (rebuild (u x)) (hp x) (hn x)).comp x (rebuild.contDiff.comp hu).contDiffAt
    exact h
  change ContDiff ℝ ∞ (fun x => T x (w x))
  simp_rw [he]
  exact ContDiff.sum fun j _ => ((b.coord j).toContinuousLinearMap.contDiff.comp hw).smul (ht j)

theorem coupledSource_smooth (κ e m : ℝ) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef) (hn : ∀ x, 0 < N (rebuild (u x)).1.1) :
    ContDiff ℝ ∞ (fun x => coupledSource κ e m (rebuild (u x))) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h := (coupledSource_smooth_at κ e m (rebuild (u x)) ⟨(hp x).det_pos,hn x⟩).comp x
    (rebuild.contDiff.comp hu).contDiffAt
  exact h

theorem spatialRhs_smooth (κ e m : ℝ) (hu : ContDiff ℝ ∞ u)
    (hp : ∀ x, (q (rebuild (u x)).1.1).PosDef) (hn : ∀ x, 0 < N (rebuild (u x)).1.1) :
    ContDiff ℝ ∞ (spatialRhs κ e m u) :=
  (coupledSource_smooth κ e m hu hp hn).add (principalAction_smooth κ e m hu hp hn hu)

#print axioms symbolDefect_eq
#print axioms transportDefect_eq
#print axioms spatial_residual
#print axioms principalAction_smooth
#print axioms coupledSource_smooth
#print axioms spatialRhs_smooth
end EMKG.Uniform.Torus.Family
