import GravityEquationMatterTime
import GravityEquationOperators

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

open CoupledSymbol (State BLinear)

/-! The matter rates are differentiated on a single physical time
slice. The entire coupled equation uses the same physical background
as the two local coefficient operators. -/

theorem evolved_matter (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (law : ContinuumLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Spatial) :
    fderiv ℝ (MatterSymbol.observed f) (t,x) timeAxis =
      MatterSymbol.kinematics (euler (continuumFlux κ e μ f)) (t,x) := by
  let v := euler (continuumFlux κ e μ f)
  have he (y : Spatial) : timeField f (t,y) = v (t,y) := law t ht y
  have g := continuumFlux_smooth κ e μ f hf
  have dA (i j : I) :
      spatialD (fun z => (timeField f z).2.1.1 j) (t,x) i =
        spatialD (fun z => (v z).2.1.1 j) (t,x) i := by
    refine spatial_slice ?_ ?_ (fun y => congrArg (fun w : CanonicalPoint => w.2.1.1 j) (he y)) x i
    · exact (contDiff_infty_iff_fderiv.mp (hf.A j)).2.clm_apply contDiff_const
    · exact contDiff_pi.mp g.snd.snd.fst.snd j
  have dφ : spatialD (fun z => (timeField f z).2.1.2) (t,x) =
      spatialD (fun z => (v z).2.1.2) (t,x) := by
    funext i
    refine spatial_slice ?_ g.snd.fst.snd
      (fun y => congrArg (fun w : CanonicalPoint => w.2.1.2) (he y)) x i
    exact (contDiff_infty_iff_fderiv.mp hf.φ).2.clm_apply contDiff_const
  rw [matter_time f hf]
  change MatterSymbol.kinematics (timeField f) (t,x) = MatterSymbol.kinematics v (t,x)
  simp only [MatterSymbol.kinematics,dA,dφ,he]

theorem continuum_coupled (κ e μ τ : ℝ) (f : Fields) (hf : RegularFields f)
    (law : ContinuumLaw κ e μ τ f) (t : ℝ) (ht : t ∈ Set.Icc 0 τ) (x : Spatial)
    (hκ : κ ≠ 0) (hp : (q (f.X (t,x))).PosDef) :
    fderiv ℝ (state f) (t,x) timeAxis = coupledSource κ e μ (fieldJet f (t,x)) +
      ∑ i, BLinear κ e μ (fieldJet f (t,x)) (axis i) (spatialD (state f) (t,x) i) := by
  refine Eq.trans ?_ (canonical_coupled κ e μ f hf (t,x) hκ hp)
  rw [state_d f hf,evolved κ e μ τ f hf law t ht,evolved_matter κ e μ τ f hf law t ht]
  refine Prod.ext ?_ rfl
  exact congrArg (fun y : CanonicalPoint => pack (y.1.1,y.2.1.2)) (law t ht x)

#print axioms evolved_matter
#print axioms continuum_coupled
end EMKG.Full.GravityEquation
