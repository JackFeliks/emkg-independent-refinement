import GravityEquationLaw
import CoupledSymbol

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

open CoupledSymbol (State Stationary)

/-! All 69 components use the same local jet and time derivative. The
first 12 positions are X and the scalar pair. The two remaining blocks
are the observed gravitational and matter variables. -/

def pack : V × Plane →L[ℝ] Stationary := bounded {
  toFun := fun x => WithLp.toLp 2 (Fin.append (fun i : Fin 10 => x.1 i) ![x.2.1,x.2.2])
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> rfl
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> rfl }

def state (f : Fields) (z : SpaceTime) : State :=
  (pack (f.X z,f.φ z),observed f z,MatterSymbol.observed f z)

def coupledRate (u : SpaceTime → CanonicalPoint) (z : SpaceTime) : State :=
  (pack ((u z).1.1,(u z).2.1.2),kinematics u z,MatterSymbol.kinematics u z)

def coupledSource (κ e μ : ℝ) (j : OJet) : State :=
  let g := represent (grad (continuumDensity κ e μ) j)
  (pack (g.1.2.1,g.2.1.2),source κ e μ j,MatterSymbol.matterSource κ e μ j)

def matterProjection : OJet →L[ℝ] MatterSymbol.Input := bounded {
  toFun := MatterSymbol.project
  map_add' := by
    intro x y
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    funext i
    fin_cases i <;> rfl
  map_smul' := by
    intro c x
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    funext i
    fin_cases i <;> rfl }

theorem matter_regular (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (MatterSymbol.observed f) :=
  matterProjection.contDiff.comp (jet_regular f hf)

theorem state_regular (f : Fields) (hf : RegularFields f) :
    ContDiff ℝ ∞ (state f) := (pack.contDiff.comp (hf.X.prodMk hf.φ)).prodMk
      ((observed_regular f hf).prodMk (matter_regular f hf))

theorem state_d (f : Fields) (hf : RegularFields f) (z a : SpaceTime) :
    fderiv ℝ (state f) z a =
      (pack (fderiv ℝ f.X z a,fderiv ℝ f.φ z a),fderiv ℝ (observed f) z a,
        fderiv ℝ (MatterSymbol.observed f) z a) := by
  have h := pack.hasFDerivAt.comp z (((hf.X.differentiable (by simp) z).hasFDerivAt).prodMk
    ((hf.φ.differentiable (by simp) z).hasFDerivAt))
  have g := ((observed_regular f hf).differentiable (by simp) z).hasFDerivAt
  have m := ((matter_regular f hf).differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun A : SpaceTime →L[ℝ] State => A a) (h.prodMk (g.prodMk m)).fderiv

theorem canonical_coupled (κ e μ : ℝ) (f : Fields) (hf : RegularFields f) (z : SpaceTime)
    (hκ : κ ≠ 0) (hp : (q (f.X z)).PosDef) :
    coupledRate (euler (continuumFlux κ e μ f)) z = coupledSource κ e μ (fieldJet f z) +
      ∑ i, CoupledSymbol.B κ e μ (fieldJet f z) (axis i) (spatialD (state f) z i) := by
  have h (i : I) : (spatialD (state f) z i).2 =
      (spatialD (observed f) z i,spatialD (MatterSymbol.observed f) z i) :=
    congrArg Prod.snd (state_d f hf z (direction i))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [coupledRate,coupledSource,Prod.fst_add,Prod.fst_sum,CoupledSymbol.B,
      Finset.sum_const_zero,add_zero]
    rfl
  · simp only [coupledRate,coupledSource,Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,
      CoupledSymbol.B,h]
    exact canonical_gravity κ e μ f hf z hκ hp
  · simp only [coupledRate,coupledSource,Prod.snd_add,Prod.snd_sum,CoupledSymbol.B,h]
    exact MatterSymbol.canonical_matter κ e μ f hf z

#print axioms matter_regular
#print axioms state_regular
#print axioms state_d
#print axioms canonical_coupled
end EMKG.Full.GravityEquation
