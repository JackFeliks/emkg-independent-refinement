import FlowCoeff
import ResidualPhysical
import BandSynthesis
import DerivativeLinear

/-! No commutation of nonlinearities through projection is assumed.
The exact residual is a sum of three individually projected functions. -/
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

theorem projectReal_add (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    projectReal b n p (u+v) = projectReal b n p u + projectReal b n p v := by
  ext1 k
  ext1 i
  have hc : Continuous (b.coord i) := (b.coord i).toContinuousLinearMap.continuous
  simp only [projectReal,PiLp.toLp_apply,PiLp.add_apply,Pi.add_apply,map_add]
  rw [sourceCoeff_add (f:=fun x => b.coord i (u x)) (g:=fun x => b.coord i (v x))
    (hc.comp hu) (hc.comp hv),mul_add]

theorem projectReal_sub (b : Module.Basis α ℝ State) (n : ℕ) (p : Freq → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    projectReal b n p (u-v) = projectReal b n p u - projectReal b n p v := by
  ext1 k
  ext1 i
  have hc : Continuous (b.coord i) := (b.coord i).toContinuousLinearMap.continuous
  simp only [projectReal,PiLp.toLp_apply,PiLp.sub_apply,Pi.sub_apply,map_sub]
  rw [sourceCoeff_sub (f:=fun x => b.coord i (u x)) (g:=fun x => b.coord i (v x))
    (hc.comp hu) (hc.comp hv),mul_sub]

theorem flow_residual (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n)
    (hr : isReal s z) (hp : ∀ x, (q (trial b s z x).1.1).PosDef)
    (hn : ∀ x, 0 < N (trial b s z x).1.1) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (up : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (un : ∀ x, 0 < N (rebuild (u x)).1.1) :
    flow b κ e m s z -
        projectReal b n (fun d => taper n d * wt s d) (spatialRhs κ e m u) =
      projectReal b n (fun d => taper n d * wt s d) (sourceDefect κ e m (poly b s z) u) +
      projectReal b n (fun d => taper n d * wt s d) (symbolDefect κ e m (poly b s z) u) +
      projectReal b n (fun d => taper n d * wt s d) (transportDefect κ e m (poly b s z) u) := by
  let p := fun d => taper n d * wt s d
  let w := poly b s z
  have hw : ContDiff ℝ ∞ w := poly_smooth b s z
  have wp : ∀ x, (q (rebuild (w x)).1.1).PosDef := hp
  have wn : ∀ x, 0 < N (rebuild (w x)).1.1 := hn
  have hflow : flow b κ e m s z = projectReal b n p (spatialRhs κ e m w) := by
    ext1 k
    ext1 i
    exact flow_coeff b κ e m s z hr hp hn k i
  have hs : Continuous (sourceDefect κ e m w u) :=
    ((coupledSource_smooth κ e m hw wp wn).sub (coupledSource_smooth κ e m hu up un)).continuous
  have hb : Continuous (symbolDefect κ e m w u) := by
    rw [symbolDefect_eq]
    exact ((principalAction_smooth κ e m hw wp wn hu).sub
      (principalAction_smooth κ e m hu up un hu)).continuous
  have ht : Continuous (transportDefect κ e m w u) :=
    (principalAction_smooth κ e m hw wp wn (hw.sub hu)).continuous
  rw [hflow,← projectReal_sub b n p (spatialRhs_smooth κ e m hw wp wn).continuous
    (spatialRhs_smooth κ e m hu up un).continuous, spatial_residual κ e m hw hu,
    projectReal_add b n p (hs.add hb) ht, projectReal_add b n p hs hb]

theorem flow_residual_bound (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n)
    (hr : isReal s z) (hp : ∀ x, (q (trial b s z x).1.1).PosDef)
    (hn : ∀ x, 0 < N (trial b s z x).1.1) (u : Spatial → State)
    (hu : ContDiff ℝ ∞ u) (up : ∀ x, (q (rebuild (u x)).1.1).PosDef)
    (un : ∀ x, 0 < N (rebuild (u x)).1.1) :
    ‖flow b κ e m s z -
        projectReal b n (fun d => taper n d * wt s d) (spatialRhs κ e m u)‖ ≤
      ‖projectReal b n (fun d => taper n d * wt s d) (sourceDefect κ e m (poly b s z) u)‖ +
      ‖projectReal b n (fun d => taper n d * wt s d) (symbolDefect κ e m (poly b s z) u)‖ +
      ‖projectReal b n (fun d => taper n d * wt s d) (transportDefect κ e m (poly b s z) u)‖ := by
  rw [flow_residual b κ e m s z hr hp hn u hu up un]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)

#print axioms projectReal_add
#print axioms projectReal_sub
#print axioms flow_residual
#print axioms flow_residual_bound
end EMKG.Uniform.Torus.Family
