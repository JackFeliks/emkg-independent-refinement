import HyperOrigin
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 560000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}

variable {f : Fields}

theorem flux_gradient (κ e μ : ℝ) (hf : RegularFields f) (z : SpaceTime) (i : Axis) :
    takeFast (spatialD (continuumFlux κ e μ f) z i) =
      lowerFlux κ (vars e f z) i +
        action κ (f.X z) (fastGradient (vars e f) z i) := by
  let v := vars e f
  let j := origin (v z)
  have D : 0 < (q j.1.1).det := by
    unfold j
    rw [origin_eq]
    exact hf.det z
  have N0 : 0 < N j.1.1 := by
    unfold j
    rw [origin_eq]
    exact hf.lapse z
  have A := ((vars_smooth e hf).differentiable (by simp) z).hasFDerivAt
  have C : (spatialD v z i).1.1 = (v z).2.1.2 i := by
    have H := congrArg (fun L : SpaceTime →L[ℝ] V => L (direction i)) A.fst.fst.fderiv
    exact H.symm
  have L := takeL.hasFDerivAt.comp z
    ((continuumFlux_smooth κ e μ f hf).differentiable (by simp) z).hasFDerivAt
  have R := takeL.hasFDerivAt.comp z
    (((jetFlux_analytic κ 0 0 (j:=originL (vars e f z)) D N0).differentiableAt (by simp)).hasFDerivAt.comp z
      (originL.hasFDerivAt.comp z A))
  have E : takeL ∘ continuumFlux κ e μ f = takeL ∘ jetFlux κ 0 0 ∘ originL ∘ v :=
    funext (origin_flux κ e μ hf)
  rw [E] at L
  have J := congrArg (fun M : SpaceTime →L[ℝ] Fast => M (direction i)) (L.unique R)
  change takeFast (spatialD (continuumFlux κ e μ f) z i) =
    takeL (fderiv ℝ (jetFlux κ 0 0) j (fixed (spatialD v z i).1.1 + put (spatialD v z i).2)) at J
  rw [C,map_add,map_add] at J
  refine J.trans (congrArg (_ + ·) ?_)
  unfold j
  rw [origin_eq]
  exact flux_high_derivative κ 0 0 (l:=((v z).1.1,0,0)) (hf.det z) (hf.lapse z) _ _

#print axioms flux_gradient
end EMKG.Full.Geometry.Charged.Jets.Hyper
