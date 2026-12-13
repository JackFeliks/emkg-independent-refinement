import AreaMagnetic
import UCAverage

/-! The averaged link curl uses only as many derivatives as the stored
magnetic field. This bound is uniform in the family parameter. -/
noncomputable section
namespace EMKG.Full.Length
open EMKG.Uniform.Torus
open GravityEquation (fields Compatible)
open CoupledSymbol (State)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem curl_uc {ι : Type} (u : ι → Spatial → State) (hu : UC 4 u)
    (co : ∀ a, Compatible (Family.freeze (u a)))
    (hf : ∀ a, RegularFields (fields (Family.freeze (u a)))) (i j : Axis) :
    UC 4 (fun a (p : SignedPoint) =>
      (oProfile (fields (Family.freeze (u a))) p).2.2.2.2 i j) := by
  simp_rw [area_magnetic _ (co _) (hf _) i j]
  exact ((hu.clm (magneticEntry i j)).pre (areaPoint i j) (areaPoint_smooth i j)).avg.avg

#print axioms curl_uc
end EMKG.Full.Length
