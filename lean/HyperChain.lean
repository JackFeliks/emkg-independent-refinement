import RawSystem
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Hyper
open Physical Finset Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 24576

variable {κ e μ : ℝ} {X : V}


variable {v : SpaceTime → State} {T : ℝ}

def Xflux (κ : ℝ) (s : State) (y : V) :=
  takeFast (fderiv ℝ (jetFlux κ 0 0) (origin s) (fixed y))

theorem origin_high (κ e μ : ℝ) 
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1) (z : SpaceTime) :
    takeFast (flux κ e μ (v z)) = takeFast (jetFlux κ 0 0 (origin (v z))) := by
  unfold flux
  rw [origin_eq,flux_high κ 0 0 (l:=((v z).1.1,0,0)) (hd z) (hn z)]
  exact flux_high κ e μ (l:=(v z).1) (hd z) (hn z) (v z).2

theorem high_dx_free (κ e μ : ℝ) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    (z : SpaceTime) (i : Axis) :
    takeFast (spatialD (fun w => flux κ e μ (v w)) z i) =
      Xflux κ (v z) (spatialD v z i).1.1 +
        action κ (v z).1.1 (fastGradient v z i) := by
  let j := origin (v z)
  have D : 0 < (q j.1.1).det := by
    unfold j
    rw [origin_eq]
    exact hd z
  have N0 : 0 < N j.1.1 := by
    unfold j
    rw [origin_eq]
    exact hn z
  have A := (hv.differentiable (by simp) z).hasFDerivAt
  have L := takeL.hasFDerivAt.comp z
    ((flux_smooth κ e μ hv hd hn).differentiable (by simp) z).hasFDerivAt
  have R := takeL.hasFDerivAt.comp z
    (((jetFlux_analytic κ 0 0 (j:=originL (v z)) D N0).differentiableAt (by simp)).hasFDerivAt.comp z
      (originL.hasFDerivAt.comp z A))
  have E : takeL ∘ (fun w => flux κ e μ (v w)) = takeL ∘ jetFlux κ 0 0 ∘ originL ∘ v :=
    funext (origin_high κ e μ hd hn)
  rw [E] at L
  have J := congrArg (fun M : SpaceTime →L[ℝ] Fast => M (direction i)) (L.unique R)
  change takeFast (spatialD (fun w => flux κ e μ (v w)) z i) =
    takeL (fderiv ℝ (jetFlux κ 0 0) j (fixed (spatialD v z i).1.1 + put (spatialD v z i).2)) at J
  rw [map_add,map_add] at J
  refine J.trans (congrArg (_ + ·) ?_)
  unfold j
  rw [origin_eq]
  exact flux_high_derivative κ 0 0 (l:=((v z).1.1,0,0)) (hd z) (hn z) _ _

theorem high_dx (κ e μ : ℝ) (hv : ContDiff ℝ ∞ v)
    (hd : ∀ z, 0 < (q (v z).1.1).det) (hn : ∀ z, 0 < N (v z).1.1)
    {z : SpaceTime} (Y : YOk v z) (i : Axis) :
    takeFast (spatialD (fun w => flux κ e μ (v w)) z i) =
      lowerFlux κ (v z) i + action κ (v z).1.1 (fastGradient v z i) := by
  rw [high_dx_free κ e μ hv hd hn, ← Y]
  rfl

#print axioms high_dx
end EMKG.Full.Geometry.Charged.Jets.Hyper
