import Galerkin
import GravityEquationImage

/-! The physical slice and the exact filtered input used by Family.flow. -/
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
open scoped ContDiff
open TimeRef
namespace Family
variable {κ e m L : ℝ} {b : Module.Basis α ℝ State} {n : ℕ}

def poly (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) (x : Spatial) :=
  readState b (profile s z) x

def isReal (s : ℕ) (z : SpaceN α n) : Prop :=
  ∀ (i : α) (x : Spatial), (∑ k, Series.phase x (mode n k) * filtered s z k i).im = 0

def spatialRhs (κ e m : ℝ) (u : Spatial → State) (x : Spatial) :=
  GravityEquation.coupledSource κ e m (GravityEquation.rebuild (u x)) +
    ∑ d, BLinear κ e m (GravityEquation.rebuild (u x)) (MatterSymbol.axis d)
      (fderiv ℝ u x (Pi.single d (1:ℝ)))

def freeze (u : Spatial → State) (z : SpaceTime) := u z.2

theorem poly_sum (b : Module.Basis α ℝ State) (s : ℕ) (z : SpaceN α n) (x : Spatial) :
    poly b s z x = ∑ i, (∑ k, phase x (mode n k) * filtered s z k i).re • b i :=
  finite_synthesis b s z x

#print axioms poly_sum
end Family
end EMKG.Uniform.Torus
