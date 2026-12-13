import BandState
import MatterSmooth

/-! Regularity of the actual Hamiltonian coefficients needed for
integrating the nonlinear physical right hand side. -/
noncomputable section
namespace EMKG.Uniform.Torus.Family
open Projection MeasureTheory UnitAddTorus Full Full.CoupledSymbol Series TimeRef
open scoped ENNReal Real ContDiff
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
variable {α : Type} [Fintype α] {n s : ℕ}
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open GravitySymbol (Input advection divergence ray change)
open GravityEquation (onlyX low coupledSource pack)

theorem gravity_principal_smooth (κ : ℝ) (ξ : I → ℝ) (v : Input)
    (X : V) (hp : (q X).PosDef) (hn : 0 < N X) :
    ContDiffAt ℝ ∞ (fun Y => GravitySymbol.principal κ Y ξ v) X := by
  have h : ContDiffAt ℝ ∞ (fun Y : V => Y) X := contDiffAt_id
  have a : ContDiffAt ℝ ∞ (fun Y => advection κ Y ξ) X :=
    ContDiffAt.sum fun i _ => (cd_shift h i).mul contDiffAt_const
  have c (i j : I) : ContDiffAt ℝ ∞ (fun Y => (wave κ).c i j Y) X :=
    ((cd_N h).pow 2).mul (cd_inv h hp.det_pos i j)
  have d : ContDiffAt ℝ ∞ (fun Y => divergence κ Y ξ v.2) X :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (c i j).fun_smul contDiffAt_const
  have p := (reduceData_order ∞ κ (X,v) hp.det_pos hn).comp X
    (h.prodMk (contDiffAt_const (c := v)))
  have r : ContDiffAt ℝ ∞ (fun Y => ray κ Y ξ (change κ Y v)) X :=
    ((a.fun_smul p).add d).prodMk (contDiffAt_pi.mpr fun i =>
      (contDiffAt_const.fun_smul p).add (a.fun_smul contDiffAt_const))
  have u := (recover_order ∞ κ (X,ray κ X ξ (change κ X v)) hp hn).comp X (h.prodMk r)
  exact u.prodMk r.snd

theorem principal_smooth_at (κ e m : ℝ) (ξ : I → ℝ) (v : State)
    (j : OJet) (hp : (q j.1.1).PosDef) (hn : 0 < N j.1.1) :
    ContDiffAt ℝ ∞ (fun w => BLinear κ e m w ξ v) j := by
  have h : ContDiffAt ℝ ∞ (fun w : OJet => w) j := contDiffAt_id
  have p := (gravity_principal_smooth κ ξ v.2.1 j.1.1 hp hn).comp j h.fst.fst
  exact contDiffAt_const.prodMk (p.prodMk
    (MatterSymbol.principal_smooth κ e m ξ v.2.2 j ⟨hp.det_pos,hn⟩))

theorem coupledSource_smooth_at (κ e m : ℝ) (j : OJet) (hj : MatterSymbol.regular j) :
    ContDiffAt ℝ ∞ (coupledSource κ e m) j := by
  have g : ContDiffAt ℝ ∞ (grad (continuumDensity κ e m)) j :=
    (MatterSymbol.smooth_density κ e m j hj).fderiv_right (by simp)
  have gr := represent_smooth.contDiffAt.comp j g
  have h (i : I) : ContDiffAt ℝ ∞ (fun w : OJet => low κ e m w (w.1.2.2.1 i)) j :=
    represent_smooth.contDiffAt.comp j
      ((MatterSymbol.hess_smooth κ e m j hj).clm_apply
        (show ContDiffAt ℝ ∞ (fun w : OJet => onlyX (w.1.2.2.1 i)) j by
          unfold onlyX
          fun_prop))
  have p : ContDiffAt ℝ ∞ (GravityEquation.source κ e m) j :=
    (gr.fst.fst.neg.add (ContDiffAt.sum fun i _ =>
      contDiffAt_pi.mp (h i).fst.snd.snd.fst i)).prodMk
      (contDiffAt_pi.mpr fun i => (h i).fst.snd.fst)
  exact (pack.contDiff.contDiffAt.comp j (gr.fst.snd.fst.prodMk gr.snd.fst.snd)).prodMk
    (p.prodMk (MatterSymbol.source_smooth κ e m j hj))

#print axioms gravity_principal_smooth
#print axioms principal_smooth_at
#print axioms coupledSource_smooth_at
end EMKG.Uniform.Torus.Family
