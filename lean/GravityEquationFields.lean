import GravityEquationTests
import GravityEquationAssembly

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

/-! Nonlinear first-order evolution of momentum and physical gradients.
The local source below retains the full matter contribution to the
configuration derivative and the mixed derivatives involving X. -/

def observed (f : Fields) : SpaceTime → Input := project ∘ fieldJet f

def kinematics (v : SpaceTime → CanonicalPoint) (z : SpaceTime) : Input :=
  ((v z).1.2,spatialD (fun w => (v w).1.1) z)

def source (κ e μ : ℝ) (j : OJet) : Input :=
  (-(represent (grad (continuumDensity κ e μ) j)).1.1 +
    ∑ i, (low κ e μ j (j.1.2.2.1 i)).1.2.2.1 i,
    fun i => (low κ e μ j (j.1.2.2.1 i)).1.2.1)

theorem source_P (κ e μ : ℝ) (j : OJet) (v : V) :
    ⟪v,(source κ e μ j).1⟫ = -grad (continuumDensity κ e μ) j (onlyX v) +
      ∑ i, hess (continuumDensity κ e μ) j (onlyX (j.1.2.2.1 i)) (onlyY i v) := by
  simp only [source,inner_add_right,inner_neg_right,inner_sum,low,testX,testY]

theorem source_Y (κ e μ : ℝ) (j : OJet) (i : I) (v : V) :
    ⟪v,(source κ e μ j).2 i⟫ =
      hess (continuumDensity κ e μ) j (onlyX (j.1.2.2.1 i)) (onlyP v) := by
  exact testP _ _

private def takeInput : OJet →L[ℝ] Input := bounded {
  toFun := project
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

theorem observed_d (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i : I) :
    spatialD (observed f) z i = project (spatialD (fieldJet f) z i) :=
  congrArg (fun L : SpaceTime →L[ℝ] Input => L (direction i)) (takeInput.hasFDerivAt.comp z
    ((jet_regular f hf).differentiable (by simp) z).hasFDerivAt).fderiv

theorem configuration_d (f : Fields) (hf : RegularFields f) (z : SpaceTime) (i : I) :
    (spatialD (fieldJet f) z i).1.1 = (fieldJet f z).1.2.2.1 i := by
  let L : OJet →L[ℝ] V := bounded {
    toFun := fun u => u.1.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact congrArg (fun A : SpaceTime →L[ℝ] V => A (direction i)) (L.hasFDerivAt.comp z
    ((jet_regular f hf).differentiable (by simp) z).hasFDerivAt).fderiv.symm

theorem kinematic_equation (g : SpaceTime → OJet) (hg : ContDiff ℝ ∞ g) (z : SpaceTime) :
    kinematics (euler g) z = (-((g z).1.1 - ∑ i, (spatialD g z i).1.2.2.1 i),
      fun i => (spatialD g z i).1.2.1) := by
  let p : OJet →L[ℝ] V := bounded {
    toFun := fun u => u.1.2.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine Prod.ext rfl ?_
  funext i
  exact congrArg (fun A : SpaceTime →L[ℝ] V => A (direction i)) (p.hasFDerivAt.comp z
    (hg.differentiable (by simp) z).hasFDerivAt).fderiv

theorem euler_assembled (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime) :
    kinematics (euler (continuumFlux κ e μ f)) z = source κ e μ (fieldJet f z) +
      assembled κ (f.X z) (spatialD (observed f) z) := by
  have hj : regular (fieldJet f z) := ⟨hf.det _,hf.lapse _⟩
  rw [kinematic_equation _ (continuumFlux_smooth κ e μ f hf)]
  apply Prod.ext
  · simp only [flux_direction κ e μ f hf, spatial_split _ _ _ _ _ hj, configuration_d f hf,
      source,assembled,Finset.sum_add_distrib,Prod.fst_add,observed_d f hf]
    rw [neg_sub,sub_eq_neg_add,← add_assoc]
    rfl
  · funext i
    simp only [flux_direction κ e μ f hf,momentum_split _ _ _ _ _ hj, configuration_d f hf,
      source,assembled,Prod.snd_add,Pi.add_apply,observed_d f hf]
    rfl

#print axioms source_P
#print axioms source_Y
#print axioms observed_d
#print axioms configuration_d
#print axioms kinematic_equation
#print axioms euler_assembled
end EMKG.Full.GravityEquation
