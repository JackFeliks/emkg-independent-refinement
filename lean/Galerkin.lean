import TrialFamily

/-! Explicit physical functions on each finite band. The formulas use
the actual Fourier integrals of the coefficients at the filtered jet.
The estimates apply on chart neighborhoods specified independently. -/
noncomputable section
namespace EMKG.Uniform.Torus
open Projection MeasureTheory Full Full.CoupledSymbol Series
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192
variable {α ι : Type} [Fintype α] {s : ℕ} {C A : ℝ} {δ : ι → ι → ℝ}
  {j : ι → Spatial → OJet}

open Physical (I q N)
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

open GravityEquation (coupledSource)

def mass (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n) :
    Form (SpaceN α n) :=
  let a := recover (fun i k x => S κ e m (trial b s z x) (b i) (b k))
  (innerSL ℝ).comp ((Projection.restrict (mode n)).comp
    ((multiplier (op a)).comp (extend (mode n))))

def flow (b : Module.Basis α ℝ State) (κ e m : ℝ) (s : ℕ) (z : SpaceN α n) :
    SpaceN α n :=
  let l := trial b s z
  let a := fun d => recover (fun i k x =>
    b.coord i (BLinear κ e m (l x) (MatterSymbol.axis d) (b k)))
  let f := fun i x => b.coord i (coupledSource κ e m (l x))
  Projection.rhs s (rotation α) (fun d => op (a d)) (filtered s z)
    (fun k => WithLp.toLp 2 (fun i => sourceCoeff (f i) (mode n k)))

variable (p : Family (s+1) δ j κ e m b A)

theorem mass_eq (t : ι) (z : SpaceN α n) (eq : trial b (s+1) z = j t) :
    mass b κ e m (s+1) z = p.form t n := by
  simp only [mass,eq,(p.hm t).recover,form]

theorem flow_eq (t : ι) (z : SpaceN α n) (eq : trial b (s+1) z = j t) :
    flow b κ e m (s+1) z = p.velocity t z := by
  have hf (i) := sourceCoeff_eq p.chart.hs (component_cap (p.hr t) i) (p.src t i)
  simp only [flow,eq,(p.hf t _).recover,hf,velocity]

include p in
theorem power (hκ : κ ≠ 0) (hs : 4 ≤ s) (hc : 1 ≤ C) (mom : Moment C)
    (big : limitCost (s+1) C A ≤ L) (hn : 0 < (n:ℝ)) (t w : ι) (z y : SpaceN α n)
    (zt : trial b (s+1) z = j t) (yw : trial b (s+1) y = j w)
    (close : δ t w ≤ ‖z-y‖) (rough : ‖z‖ ≤ L)
    (smooth : Size (s+2) (mode n) (fun i => ‖filtered (s+1) y i‖) L) :
    mass b κ e m (s+1) z (z-y) (flow b κ e m (s+1) z - flow b κ e m (s+1) y)
        ≤ stageCost s C L * ‖z-y‖^2 ∧
      ‖weaken α n (flow b κ e m (s+1) z)‖ ≤ speedCost s C L := by
  rw [p.mass_eq t z zt,p.flow_eq t z zt,p.flow_eq w y yw]
  have hL : 0 ≤ L := (norm_nonneg _).trans rough
  exact (p.stage hκ hs (zero_le_one.trans hc) mom big hn t w z y close
    (filtered_size _ rough) smooth).energy hs hn hc hL mom

#print axioms mass_eq
#print axioms flow_eq
#print axioms power
end Family
end EMKG.Uniform.Torus
