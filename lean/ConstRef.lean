import ActualSmooth
import ActualFree

/-! No spatial reference bounds are required as extra inputs when both
endpoints are constant. All differentiated wave components vanish. -/
noncomputable section
namespace EMKG.Full.Geometry.Charged.Jets.Cauchy
open EMKG.Full.Algebra Repair.JetVariation
open Repair.Midpoint (mid)
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 24576
set_option maxRecDepth 8192

theorem constant_step {n : ℕ} {κ L k : ℝ} {x v : Phase (Grid n)}
    (hL : 0 ≤ L) (hx : ∀ i j, site x i = site x j)
    (hv : ∀ i j, site v i = site v j)
    (hs : Selector.jump (moves n) (spacing n) x v ≤ k*L) :
    Selector.StepBounds (moves n) (spacing n) κ L k x v := by
  constructor
  · have hm : mid v x = fromSites (fun _ : Grid n => site (mid v x) 0) := by
      rw [← from_site (mid v x)]
      apply congrArg fromSites
      funext i
      change mid (site v i) (site x i) = mid (site v 0) (site x 0)
      rw [hv i 0, hx i 0]
    rw [hm]
    constructor <;> intros <;>
      simp [Repair.Energy.D, Repair.Energy.R, readout, waveState, Full.config,
        Full.moment, fromSites, Repair.JetVariation.W, Y, Z, d, r, two_mul, hL]
    have jy (i j : Grid n) : Y (moves n) (spacing n + spacing n)⁻¹ (fun _ => (site (mid v x) 0).1.1) i = Y (moves n) (spacing n + spacing n)⁻¹ (fun _ => (site (mid v x) 0).1.1) j := rfl
    rename_i c i z
    rw [jy ((moves n i) z) ((moves n i).symm z), sub_self, abs_zero, mul_zero]
    exact hL
  · intro i
    exact (norm_le_pi_norm (fun j => J (moves n) (spacing n) j (v-x)) i).trans hs

#print axioms constant_step
end EMKG.Full.Geometry.Charged.Jets.Cauchy
