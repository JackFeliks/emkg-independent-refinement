import DiagRate
import DiagGradient

/-! Any positive isotropic solution of the ten stage equations supplies
the derivative of the full homogeneous Hamiltonian against every
canonical variation, without imposing the constraints at the stage. -/

noncomputable section
namespace EMKG.Branch
open EMKG.Full EMKG.Full.Geometry EMKG.Full.Geometry.Charged
open Physical ScalarVariation Gowdy Hamilton Repair.Midpoint Repair.Midpoint.Gauge
open scoped Matrix ContDiff RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576


theorem iso_variation {k n a m s φ p : ℝ} (ha : 0 < a)
    (hc : CanonicalStage k n (fun _ => a) (fun _ => m) s φ p) (hk : k ≠ 0)
    (U : CanonicalPoint) :
    HasDerivAt (fun r : ℝ => homogeneousH 3 1 (1/2) (pointD a m n s φ p + r • U))
      (pointOmega ((2/k) • (pointD a m n s φ p - ExactTest.node 1 0)) U) 0 := by
  rw [← stage_speed ha hc hk]
  exact pointD_variation _ _ _ _ _ _ ha U

end EMKG.Branch
