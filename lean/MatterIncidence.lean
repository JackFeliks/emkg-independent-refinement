import MatterShear

/-! Symmetry in the moving positive form, with both gravitational and
matter backgrounds free to vary from point to point. -/
noncomputable section
namespace EMKG.Full.MatterSymbol
open Physical Relative Repair.Midpoint Repair.Midpoint.Gauge
open scoped ContDiff
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 24576

/-- Scalar divergence and gradient, electric divergence of the ordered
curl covector, and curl of the potential velocity. -/
def incidence (ξ : Vec) (g : OJet) : Fast :=
  let E := g.2.2.1.2
  (∑ i, ξ i • g.2.2.2.1.2 i, fun i => ξ i • g.2.1.2,
   fun j => ∑ i, ξ i * (g.2.2.2.2 i j - g.2.2.2.2 j i),
   ![ξ 1 * E 2 - ξ 2 * E 1, ξ 2 * E 0 - ξ 0 * E 2, ξ 0 * E 1 - ξ 1 * E 0])

theorem incidence_symmetric (ξ : Vec) (a b : OJet) :
    odot a (fast (incidence ξ b)) = odot b (fast (incidence ξ a)) := by
  simp [odot,fast,raw,incidence,skewB,dot,Fin.sum_univ_three]
  ring

theorem shear_zero (e : ℝ) (φ : Plane) (x : Fast) : shear e φ (0,x) = x := by
  simp [shear, chargedD]

#print axioms incidence_symmetric
#print axioms shear_zero
end EMKG.Full.MatterSymbol

